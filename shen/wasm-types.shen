(tc +)

(datatype wtype
  __________
  i32 : wtype;

  __________
  i64 : wtype;)

(datatype instr
  N : number;
  ____________________
  [i32-const N] : instr;

  N : number;
  ____________________
  [i64-const N] : instr;

  I : number;
  ____________________
  [local-get I] : instr;

  ____________
  i32-add : instr;
  ____________
  i32-sub : instr;
  ____________
  i32-mul : instr;
  ____________
  i32-and : instr;
  ____________
  i32-or : instr;
  ____________
  i32-xor : instr;
  ____________
  i32-shl : instr;
  ____________
  i32-shr-s : instr;
  ____________
  i32-shr-u : instr;
  ____________
  i32-eqz : instr;)

(datatype stack-effect
  ____________________________________
  [effect [] S S] : stack-effect;

  [effect Rest [i32 | S] SOut] : stack-effect;
  ____________________________________________
  [effect [[i32-const N] | Rest] S SOut] : stack-effect;

  [effect Rest [i64 | S] SOut] : stack-effect;
  ____________________________________________
  [effect [[i64-const N] | Rest] S SOut] : stack-effect;

  [effect Rest [i32 | S] SOut] : stack-effect;
  ____________________________________________
  [effect [i32-add | Rest] [i32 i32 | S] SOut] : stack-effect;

  [effect Rest [i32 | S] SOut] : stack-effect;
  ____________________________________________
  [effect [i32-sub | Rest] [i32 i32 | S] SOut] : stack-effect;

  [effect Rest [i32 | S] SOut] : stack-effect;
  ____________________________________________
  [effect [i32-mul | Rest] [i32 i32 | S] SOut] : stack-effect;

  [effect Rest [i32 | S] SOut] : stack-effect;
  ____________________________________________
  [effect [i32-and | Rest] [i32 i32 | S] SOut] : stack-effect;

  [effect Rest [i32 | S] SOut] : stack-effect;
  ____________________________________________
  [effect [i32-or | Rest] [i32 i32 | S] SOut] : stack-effect;

  [effect Rest [i32 | S] SOut] : stack-effect;
  ____________________________________________
  [effect [i32-xor | Rest] [i32 i32 | S] SOut] : stack-effect;

  [effect Rest [i32 | S] SOut] : stack-effect;
  ____________________________________________
  [effect [i32-shl | Rest] [i32 i32 | S] SOut] : stack-effect;

  [effect Rest [i32 | S] SOut] : stack-effect;
  ____________________________________________
  [effect [i32-shr-s | Rest] [i32 i32 | S] SOut] : stack-effect;

  [effect Rest [i32 | S] SOut] : stack-effect;
  ____________________________________________
  [effect [i32-shr-u | Rest] [i32 i32 | S] SOut] : stack-effect;

  [effect Rest [i32 | S] SOut] : stack-effect;
  ____________________________________________
  [effect [i32-eqz | Rest] [i32 | S] SOut] : stack-effect;)
