import VerifiedTalmud.Catalog
/-! 29b:2–3. A true flag marks an inconsequential matter. The flags record the admission and consent to the people present serving as witnesses. -/
namespace Talmud.HiddenWitnessesAdmission
open Catalog

def paragraph2 : List String := ["(אמר)", "רב", "פפא", "בריה", "דרב", "אחא", "בר", "אדא", "הכי", "אמרינן", "משמיה", "דרבא", "כל", "מילי", "דכדי", "לא", "דכירי", "אינשי"]
def paragraph3 : List String := ["ההוא", "דאכמין", "ליה", "עדים", "לחבריה", "בכילתיה", "אמר", "ליה", "מנה", "לי", "בידך", "אמר", "ליה", "הן", "אמר", "עירי", "ושכבי", "ליהוו", "עלך", "סהדי", "א\"ל", "לא", "אמר", "רב", "כהנא", "הא", "אמר", "ליה", "לא"]

def words : List String := paragraph2 ++ paragraph3
abbrev remembered (trivial : Bool) := !trivial
abbrev bound (admitted consented : Bool) := admitted && consented

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 1 = ["דרבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 6 = ["כל", "מילי", "דכדי", "לא", "דכירי", "אינשי"]) ∧
    (remembered t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 43).take 4 = ["הא", "אמר", "ליה", "לא"]) ∧
    (bound true false = false ∧ (bound a c = true ↔ a = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.HiddenWitnessesAdmission
