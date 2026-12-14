import VerifiedTalmud.Catalog
/-! 11b:2–4. The first flag says both statements give the speaker’s own view; the second that they address the same case. One of Reish Lakish’s statements is his teacher’s view; both of Rabbi Yoḥanan’s are his own. The braid counts as a partition for diverse kinds when the poles are ten cubits apart, and not when they are more than ten. -/
namespace Talmud.BraidOfVinesBetweenPoles
open Catalog

def paragraph2 : List String := ["בשלמא", "דריש", "לקיש", "אדר\"ל", "לא", "קשיא", "הא", "דידיה", "הא", "דרביה", "אלא", "דרבי", "יוחנן", "אדר'", "יוחנן", "קשיא"]
def paragraph3 : List String := ["אי", "אמרת", "בשלמא", "התם", "על", "גבן", "הכא", "מן", "הצד", "שפיר", "אלא", "אי", "אמרת", "אידי", "ואידי", "מן", "הצד", "מאי", "איכא", "למימר"]
def paragraph4 : List String := ["לעולם", "אידי", "ואידי", "מן", "הצד", "התם", "בעשר", "הכא", "ביותר", "מעשר"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev conflicting (bothOwnView sameCase : Bool) := bothOwnView && sameCase
abbrev braidSuffices (polesApart : Nat) : Prop := polesApart ≤ 10

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 3 = ["בשלמא", "דריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 3 = ["אלא", "דרבי", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 4 = ["הא", "דידיה", "הא", "דרביה"]) ∧
    (conflicting false s = false ∧ conflicting true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 41).take 5 = ["התם", "בעשר", "הכא", "ביותר", "מעשר"]) ∧
    (braidSuffices 10 ∧ ¬ braidSuffices 11) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BraidOfVinesBetweenPoles
