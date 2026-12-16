import VerifiedTalmud.Catalog
/-! 142b:6. Code a permitted target as one and a prohibited target as zero. For positive amounts of effort, the question gives priority to handling the barrel even if moving the stone would be easier. The question rules out direct handling of the stone on this ground regardless of the saving. The next paragraph proposes Rabban Shimon ben Gamliel by analogy with selecting legumes. -/
namespace Talmud.MovingTheBarrelAmongBarrels
open Catalog

def words : List String := ["[היתה", "בין", "החביות", "כו']:", "מאן", "תנא", "דכל", "היכא", "דאיכא", "איסורא", "והיתרא", "בהיתרא", "טרחינן", "באיסורא", "לא", "טרחינן"]

abbrev choose882 (allowed cost : Nat) := allowed = 1 ∧ 0 < cost

theorem textualCase (stone barrel : Nat) :
    ((words.drop 4).take 9 = ["מאן", "תנא", "דכל", "היכא", "דאיכא", "איסורא", "והיתרא", "בהיתרא", "טרחינן"]) ∧
    (0 < stone → stone < barrel → choose882 1 barrel ∧ ¬ choose882 0 stone) := by
  refine ⟨by decide, ?_⟩
  unfold choose882
  omega

theorem consequence (cost : Nat) :
    ((words.drop 13).take 3 = ["באיסורא", "לא", "טרחינן"]) ∧
    (¬ choose882 0 cost) := by
  refine ⟨by decide, ?_⟩
  unfold choose882
  omega

end Talmud.MovingTheBarrelAmongBarrels
