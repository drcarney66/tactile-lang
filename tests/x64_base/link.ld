/* The layout of a compiler executable: RX text, R rodata, a non-executable stack. */
ENTRY(_start)
PHDRS {
  text PT_LOAD FLAGS(5);
  rodata PT_LOAD FLAGS(4);
  stack PT_GNU_STACK FLAGS(6);
}
SECTIONS {
  . = 0x401000;
  .text : { *(.text) } :text
  . = ALIGN(0x1000);
  .rodata : { *(.rodata) } :rodata
  /DISCARD/ : { *(.note*) }
}
