import VerifiedTalmud.Catalog
/-! 29a:1–2. The sequence continues Rav Yehuda’s list from 28b. In this historical text true denotes a fast or small fish and false the alternative in each pair. This is a textual classification only. Compare only the second and third days in the two orders recorded by this ancient account. This theorem makes no claim of efficacy or safety. -/
namespace Talmud.TheTwoReversalsInTheContinuationOfRavYehuda
open Catalog

def paragraph1 : List String := ["לחספניתא", "וחילופא", "סכנתא"]
def paragraph2 : List String := ["חלא", "לסיבורי", "ומוניני", "לתעניתא", "וחילופא", "סכנתא", "תחלי", "וסיבורא", "סכנתא", "אישתא", "וסיבורא", "סכנתא", "כאיב", "עינא", "וסבורי", "סכנתא", "שני", "לדג", "דם", "שני", "לדם", "דג", "שלישי", "לו", "סכנתא"]

def words : List String := paragraph1 ++ paragraph2
abbrev pairing1547 (afterFast fish : Bool) := afterFast == fish
abbrev next1547 (fishFirst : Bool) (day : Nat) := (fishFirst, day) ∈ [(true,2),(false,2)]
def inPassage (p : Person) : Bool := [«rav-yehudah-b-yechezkel»].contains p

theorem textualCase (a f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 6 = ["חלא", "לסיבורי", "ומוניני", "לתעניתא", "וחילופא", "סכנתא"]) ∧
    (pairing1547 a f ≠ pairing1547 a (!f)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> decide

theorem consequence (f : Bool) (d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 19).take 9 = ["שני", "לדג", "דם", "שני", "לדם", "דג", "שלישי", "לו", "סכנתא"]) ∧
    (next1547 f 2 ∧ ¬ next1547 f 3 ∧ (next1547 f d ↔ next1547 (!f) d)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> simp [next1547]

end Talmud.TheTwoReversalsInTheContinuationOfRavYehuda
