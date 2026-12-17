.DEFAULT_GOAL := run

run:
	cargo run -- example.tt

examples:
	./tests/run_examples.sh

test:
	cargo test
	./tests/run_examples.sh

.PHONY: run examples test
