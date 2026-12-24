import Checker.Propose

namespace Malfatti.Cores.N16

theorem T16_32 : piece 16 (Propose.pass .triangle 16 (Propose.roots .triangle 16 8)) 14 32 5 = true := by native_decide

end Malfatti.Cores.N16
