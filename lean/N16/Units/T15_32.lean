import Checker.Propose

namespace Malfatti.Cores.N16

theorem T15_32 : piece 15 (Propose.pass .triangle 16 (Propose.roots .triangle 16 8)) 14 32 15 = true := by native_decide

end Malfatti.Cores.N16
