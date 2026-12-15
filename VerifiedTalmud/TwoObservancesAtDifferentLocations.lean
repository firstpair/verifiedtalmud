import VerifiedTalmud.Catalog
/-! 70a:9–10. Model the explanation of the mishna using zero available time and positive travel time. The principle of Reish Lakish is a proposed objection. The honor of a large assembly motivates the question. Under the stated permission, compare time available with travel time. -/
namespace Talmud.TwoObservancesAtDifferentLocations
open Catalog

def paragraph9 : List String := ["הרואה", "כהן", "גדול", "כו'", "לא", "מפני", "שאינו", "רשאי", "פשיטא", "מהו", "דתימא", "כדריש", "לקיש", "דאמר", "ריש", "לקיש", "אין", "מעבירין", "על", "המצות"]
def paragraph10 : List String := ["ומאי", "מצוה", "(משלי", "יד,", "כח)", "ברב", "עם", "הדרת", "מלך", "קמ\"ל"]

def words : List String := paragraph9 ++ paragraph10
abbrev canSeeBoth (permitted : Bool) (gap travel : Nat) : Prop := permitted = true ∧ travel ≤ gap

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 14).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 4 = ["לא", "מפני", "שאינו", "רשאי"] ∧
     (words.drop 13).take 7 = ["דאמר", "ריש", "לקיש", "אין", "מעבירין", "על", "המצות"]) ∧
    (0 < t → ¬ canSeeBoth true 0 t) := by
  refine ⟨by decide, ?_⟩
  unfold canSeeBoth; omega

theorem consequence (g t : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 20).take 2 = ["ומאי", "מצוה"] ∧
     (words.drop 25).take 5 = ["ברב", "עם", "הדרת", "מלך", "קמ\"ל"]) ∧
    (canSeeBoth true g t ↔ t ≤ g) := by
  refine ⟨by decide, ?_⟩
  simp [canSeeBoth]

end Talmud.TwoObservancesAtDifferentLocations
