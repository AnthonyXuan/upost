# Verification Round Demo

Here are the structure of the codes. The walkthrough below assumes you distribute two sibling folders:

```
upost/
├─ sonobe/                # main repo with the folding schemes and example
└─ r1cs-std_yelhousni/    # custom ark-r1cs-std fork with the gadgets we rely on
```

*Note: Two sibling folders are built on top of https://github.com/privacy-ethereum/sonobe and https://github.com/flyingnobita/r1cs-std_yelhousni rev="b4bab0c", respectively.*

All commands should be executed from inside the `sonobe/` folder.

## Prerequisites

- Rust toolchain 1.72 or newer (check with `rustc --version`).
- Plenty of RAM; Nova + KZG preprocessing can take up to 64 GB.

Initial setup:

```bash
cd upost/sonobe
cargo fetch
```

## Building

Compile-time validation of the example:

```bash
cargo check --example verification_round
```

This compiles the gadgets, Nova plumbing, and the example entry point without running anything.

## Running the Code

Execute the code in release mode:

```bash
cargo run --release --example verification_round
```

You should see output along the lines of:

```
Completed Nova::prove_step 0
Completed Nova::prove_step 1
...
```

This confirms the Merkle/VDF/PoS gadgets constrain the state properly across multiple folds.