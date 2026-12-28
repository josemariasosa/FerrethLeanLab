import Ethereum.Theory.OpcodeLemmas
import LeanRV64D.DecodeExt
import AuditCommon

#check Ethereum.EVM.step_not
#check Ethereum.EVM.Xstep
#check Ethereum.UInt256.lnot
#check Ethereum.Fork.cancun
#check LeanRV64D.Functions.ext_decode
#check LeanRV64D.Functions.execute
#check FerrethLeanLab.Extracted.NotImage.bodyWords

run_cmd ReferenceAudit.emit true

