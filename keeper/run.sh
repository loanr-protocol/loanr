#!/bin/bash
# Keeps the loanr liquidation bot running and restarts it if it exits.
cd "$(dirname "$0")"
while true; do node bot.mjs >> "${KEEPER_OUT:-keeper.out}" 2>&1; echo "$(date '+%F %T') restart" >> "${KEEPER_LOG:-keeper.log}"; sleep 5; done
