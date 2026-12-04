# Locks on the shared directories of build/, taken by every script that
# certifies books in such a directory or writes its files, so that two runs
# of those scripts, whether a person, another script or the commit suite
# starts them, never write one directory at once.  A script sources this
# file from the root of the repository and calls
#
#   lock_directory DIR
#
# before it writes DIR.  The lock is the directory DIR.lock, whose file pid
# holds the number and the start time of the process that took it.
# lock_directory waits while that process lives, and says so once on
# standard error; it takes over a lock whose process has ended, so that a
# run that was killed leaves no lock that matters.  A script goes on at
# once if its own process or one of its ancestors holds the lock, as when
# export/book.sh, holding a lock, runs a script that takes it again.
# The owner passes its recorded locks to child scripts in the environment,
# so inheritance also works when process ancestry cannot be queried.
# unlock_directory DIR gives the lock up if this process holds it; a script
# that ends without calling it leaves a lock that the next one takes over.

# The start time of the process $1, as ps prints it, or nothing.
lock_started() {
  ps -o lstart= -p "$1" 2>/dev/null || true
}

# Whether the process that the line "PID START" of a pid file names lives.
lock_alive() {
  lock_pid=${1%% *}
  [ -n "$lock_pid" ] || return 1
  kill -0 "$lock_pid" 2>/dev/null || return 1
  [ "$(lock_started "$lock_pid")" = "${1#* }" ]
}

# Whether the process $1 is this process or one of its ancestors.
lock_ancestor() {
  lock_p=$$
  while [ -n "$lock_p" ] && [ "$lock_p" -gt 1 ]
  do
    if [ "$lock_p" = "$1" ]
    then
      return 0
    fi
    lock_p=$(ps -o ppid= -p "$lock_p" 2>/dev/null | tr -d ' ' || true)
  done
  return 1
}

# Whether the recorded owner of lock path $1 passed its identity $2 down
# to this script and its process still lives.
lock_inherited() {
  case ${BOYMOO_LOCK_OWNERS-} in
    *"
$1 $2
"*) kill -0 "${2%% *}" 2>&- ;;
    *) return 1 ;;
  esac
}

# Removes the lock $lock_path, which the line $1 named when it was found
# stale.  If another process took the lock over in the meantime, its lock
# is put back.
lock_take_over() {
  if mv "$lock_path" "$lock_path.$$" 2>/dev/null
  then
    if [ "$(cat "$lock_path.$$/pid" 2>/dev/null || true)" = "$1" ] ||
      [ -e "$lock_path" ] ||
      ! mv "$lock_path.$$" "$lock_path" 2>/dev/null
    then
      rm -rf "$lock_path.$$"
    fi
  fi
}

lock_directory() {
  lock_path=${1%/}.lock
  mkdir -p "$(dirname "$lock_path")"
  lock_said=
  lock_empty=0
  while ! mkdir "$lock_path" 2>/dev/null
  do
    lock_line=$(cat "$lock_path/pid" 2>/dev/null || true)
    if [ -n "$lock_line" ]
    then
      lock_empty=0
      if lock_inherited "$lock_path" "$lock_line" || lock_ancestor "${lock_line%% *}"
      then
        return 0
      fi
      if ! lock_alive "$lock_line"
      then
        lock_take_over "$lock_line"
        continue
      fi
    else
      # A lock with no pid for a minute was left by a process that ended
      # between taking it and writing its pid.
      lock_empty=$((lock_empty + 1))
      if [ "$lock_empty" -ge 60 ]
      then
        lock_take_over ''
        lock_empty=0
        continue
      fi
    fi
    if [ -z "$lock_said" ]
    then
      echo "$0: waiting for $lock_path, held by process ${lock_line%% *}" >&2
      lock_said=1
    fi
    sleep 1
  done
  lock_line="$$ $(lock_started $$)"
  printf '%s\n' "$lock_line" > "$lock_path/pid" || return 1
  BOYMOO_LOCK_OWNERS="${BOYMOO_LOCK_OWNERS-}
$lock_path $lock_line
"
  export BOYMOO_LOCK_OWNERS
}

unlock_directory() {
  lock_line=$(cat "${1%/}.lock/pid" 2>/dev/null || true)
  if [ "${lock_line%% *}" = "$$" ]
  then
    rm -rf "${1%/}.lock"
  fi
}
