import VerifiedTalmud.Catalog
/-! 51a:16–17. Each flag records one feature of the wording, such as naming the buyer. The Mishnah has the word and the baraita does not. -/
namespace Talmud.NeitherNatanNorYehuda
open Catalog

def paragraph16 : List String := ["מי", "שהוטל", "עליו", "ידו", "על", "העליונה", "וכו':", "מני", "מתניתין", "לא", "רבי", "נתן", "ולא", "רבי", "יהודה", "הנשיא"]
def paragraph17 : List String := ["אי", "רבי", "נתן", "מתניתין", "קתני", "רצה", "וברייתא", "לא", "קתני", "רצה", "אי", "רבי", "יהודה", "הנשיא", "מתניתין", "קתני", "לוקח", "ברייתא", "קתני", "מוכר"]

def words : List String := paragraph16 ++ paragraph17
abbrev agrees (mishnah baraita : Bool) := mishnah == baraita

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 11).take 1 = ["נתן"]) else
  if p = «rabi» then decide ((words.drop 14).take 2 = ["יהודה", "הנשיא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 9).take 7 = ["לא", "רבי", "נתן", "ולא", "רבי", "יהודה", "הנשיא"] ∧
     (words.drop 30).take 6 = ["מתניתין", "קתני", "לוקח", "ברייתא", "קתני", "מוכר"]) ∧
    (agrees a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 19).take 7 = ["מתניתין", "קתני", "רצה", "וברייתא", "לא", "קתני", "רצה"]) ∧
    (agrees true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeitherNatanNorYehuda
