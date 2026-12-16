import VerifiedTalmud.Catalog
/-! 59a:13. Treat the husband’s prior claim as continuing until divorce. The time of declaration and the proposed time of effect may differ. The answer defers effect until divorce. Absence of this obstacle alone does not establish validity against further objections. -/
namespace Talmud.DeferredConsecrationOfEarnings
open Catalog

def words : List String := ["וכי", "קאמרה", "הכי", "מי", "מקדש'", "הא", "משעבדא", "ליה", "דאמרה", "לכי", "מיגרשה"]

abbrev blocked654 (divorce effective : Nat) := effective < divorce

theorem textualCase (now d : Nat) :
    ((words.drop 0).take 8 = ["וכי", "קאמרה", "הכי", "מי", "מקדש'", "הא", "משעבדא", "ליה"]) ∧
    (now < d → blocked654 d now) := by
  refine ⟨by decide, ?_⟩
  unfold blocked654
  omega

theorem consequence (d t : Nat) :
    ((words.drop 8).take 3 = ["דאמרה", "לכי", "מיגרשה"]) ∧
    (¬ blocked654 d d ∧ (¬ blocked654 d t → d ≤ t)) := by
  refine ⟨by decide, ?_⟩
  unfold blocked654
  omega

end Talmud.DeferredConsecrationOfEarnings
