import VerifiedTalmud.Catalog
/-! 61a:5–6. A kosher bird is modelled as needing all four signs; the other listed birds have three, so one sign is missing and they are not eaten. If any bird with three signs is forbidden, one with two (the crow) is forbidden all the more: it lacks at least two signs. Hence the verse listing the crow would be unnecessary. -/
namespace Talmud.CrowAndTheThreeSigns
open Catalog

def paragraph5 : List String := ["ונילף", "מינייהו", "מה", "התם", "תלתא", "ולא", "אכלינן", "אף", "כל", "תלתא", "ולא", "ניכול", "וכל", "שכן", "תרי", "וחד"]
def paragraph6 : List String := ["אם", "כן", "עורב", "דכתב", "רחמנא", "למה", "לי", "השתא", "דאית", "ליה", "תלתא", "לא", "אכלינן", "דאית", "ליה", "תרי", "מיבעיא"]

def words : List String := paragraph5 ++ paragraph6
abbrev missingSigns (signs : Nat) : Nat := 4 - signs

theorem textualCase (n : Nat) :
    ((words.drop 2).take 5 = ["מה", "התם", "תלתא", "ולא", "אכלינן"]) ∧
    (n = 3 → missingSigns n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold missingSigns
  omega

theorem consequence (n : Nat) :
    ((words.drop 29).take 4 = ["דאית", "ליה", "תרי", "מיבעיא"]) ∧
    (n ≤ 2 → missingSigns n ≥ 2) := by
  refine ⟨by decide, ?_⟩
  unfold missingSigns
  omega

end Talmud.CrowAndTheThreeSigns
