import VerifiedTalmud.Catalog
/-! 15a:18. Like a flask spout. Two fingers. -/
namespace Talmud.MixingImmersionPools
open Catalog

def words : List String := ["ותנן", "עירוב", "מקואות", "כשפופרת", "הנוד", "בעובייה", "ובחללה", "כשתי", "אצבעות", "חוזרות", "למקומן", "שמע", "מינה", "עשו", "התם"]

abbrev fingers3793 : Nat := 2

theorem textualCase  :
    ((words.drop 1).take 4 = ["עירוב", "מקואות", "כשפופרת", "הנוד"]) ∧
    (fingers3793 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["כשתי", "אצבעות", "חוזרות", "למקומן"]) ∧
    (fingers3793 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MixingImmersionPools
