import VerifiedTalmud.Catalog
/-! 133b:11–13. PARTITION The list cited by Rav Ḥisda divides the gifts to Aaron and his sons into three location groups. -/
namespace Talmud.PriestlyGiftGroups
open Catalog

def distribution (p : Person) := if p = «aaron» then [10,4,10] else ([] : List Nat)

theorem uniqueMiddle (n : Nat) :
    10+n+10 = (distribution «aaron»).sum ↔ n = 4 := by
  change 10+n+10 = 24 ↔ _; omega

theorem outer (n : Nat) :
    n+4+n = (distribution «aaron»).sum ↔ n = 10 := by
  change n+4+n = 24 ↔ _; omega

end Talmud.PriestlyGiftGroups
