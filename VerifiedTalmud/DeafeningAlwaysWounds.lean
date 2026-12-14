import VerifiedTalmud.Catalog
/-! 86a:2–4. Rabbah said one who deafens his father is executed, since deafening is impossible without a wound: a drop of blood falls in his ear. Rabbah is Rabbah bar Naḥmani. He shaved him; and since hair grows back, that is the very question asked. -/
namespace Talmud.DeafeningAlwaysWounds
open Catalog

def paragraph2 : List String := ["האי", "לא", "עשה", "חבורה", "היכי", "דמי", "לאו", "כגון", "שהכהו", "על", "ידו", "וסופו", "לחזור", "וקתני", "חייב", "בכולן"]
def paragraph3 : List String := ["אמרי", "הכא", "במאי", "עסקינן", "כגון", "שחירשו", "ולא", "עשה", "בו", "חבורה", "והאמר", "רבה", "החורש", "את", "אביו", "נהרג", "לפי", "שאי", "אפשר", "לחרישה", "בלא", "חבורה", "טיפתא", "דדמא", "נפלה", "ליה", "באודניה"]
def paragraph4 : List String := ["אלא", "הכא", "במאי", "עסקינן", "כגון", "שגילחו", "גילחו", "מהדר", "הדר", "והיינו", "בעיין"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev noWound (deafened shaved : Bool) : Bool := !deafened && shaved

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 27).take 1 = ["רבה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 32).take 6 = ["לפי", "שאי", "אפשר", "לחרישה", "בלא", "חבורה"]) ∧
    (noWound true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 43).take 6 = ["אלא", "הכא", "במאי", "עסקינן", "כגון", "שגילחו"]) ∧
    (noWound false true = true ∧ noWound false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeafeningAlwaysWounds
