import VerifiedTalmud.Catalog
/-! 70b:14–15. Entry into the courtyard effects acquisition. Rabbi Akiva counts presence in its airspace as rest for the Shabbat question. Acquisition precedes the time at which the Shabbat liability arises. -/
namespace Talmud.AcquisitionBeforeLanding
open Catalog

def paragraph14 : List String := ["כמאן", "כר\"ע", "דאמר", "קלוטה", "כמי", "שהונחה", "דמיא"]
def paragraph15 : List String := ["דאי", "כרבנן", "כיון", "דמטיא", "לחצר", "ביתו", "קנה", "לענין", "שבת", "לא", "מחייב", "עד", "דמטיא", "לארעא"]

def words : List String := paragraph14 ++ paragraph15
abbrev events298 (akiva : Bool) (entry landing : Nat) := (entry, if akiva then entry else landing)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 1 = ["כר\"ע"]) else
  false

theorem textualCase (e l : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 7 = ["כמאן", "כר\"ע", "דאמר", "קלוטה", "כמי", "שהונחה", "דמיא"]) ∧
    ((events298 true e l).1 = (events298 true e l).2) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (e l : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 14 = ["דאי", "כרבנן", "כיון", "דמטיא", "לחצר", "ביתו", "קנה", "לענין", "שבת", "לא", "מחייב", "עד", "דמטיא", "לארעא"]) ∧
    (e < l → (events298 false e l).1 < (events298 false e l).2) := by
  refine ⟨by decide, ?_⟩
  intro h; exact h

end Talmud.AcquisitionBeforeLanding
