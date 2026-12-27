guest_word_0:
    addi t1, s0, -2048
    addi t1, t1, -2048
    ld t0, 32(t1)
    addi t2, zero, 3
    bgeu t0, t2, guest_word_0_gas_sufficient
    jal zero, out_of_gas_exit
guest_word_0_gas_sufficient:
    sub t0, t0, t2
    sd t0, 32(t1)
    bgeu s0, s1, guest_word_0_underflow
    ld t0, -32(s1)
    xori t0, t0, -1
    sd t0, -32(s1)
    ld t0, -24(s1)
    xori t0, t0, -1
    sd t0, -24(s1)
    ld t0, -16(s1)
    xori t0, t0, -1
    sd t0, -16(s1)
    ld t0, -8(s1)
    xori t0, t0, -1
    sd t0, -8(s1)
    jal zero, normal_exit
guest_word_0_underflow:
    jal zero, binary_stack_underflow_exit
normal_exit:
    addi t1, s0, -2048
    addi t1, t1, -2048
    sd s1, 16(t1)
    ld t0, 32(t1)
    sd t0, 40(t1)
    addi t0, zero, 1
    sd t0, 64(t1)
    sd t0, 0(t1)
    jalr zero, -4(t1)
binary_stack_underflow_exit:
    addi t1, s0, -2048
    addi t1, t1, -2048
    sd s1, 16(t1)
    addi t0, zero, 2
    sd t0, 8(t1)
    sd zero, 32(t1)
    sd zero, 40(t1)
    addi t0, zero, 2
    sd t0, 0(t1)
    jalr zero, -4(t1)
out_of_gas_exit:
    addi t1, s0, -2048
    addi t1, t1, -2048
    sd s1, 16(t1)
    addi t0, zero, 3
    sd t0, 8(t1)
    sd zero, 32(t1)
    sd zero, 40(t1)
    addi t0, zero, 2
    sd t0, 0(t1)
    jalr zero, -4(t1)
