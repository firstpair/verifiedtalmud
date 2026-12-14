import VerifiedTalmud.Catalog
/-! 73a:7–8. A man receives a share even if blemished; a minor does not even if unblemished. The first flag is an adult; the second a blemish. “Every” is already used for the teaching of Rabbi Yosei son of Rabbi Yehuda, so the rule comes from “and every”. The first flag is that “every” is used elsewhere; the second the word “and every”. -/
namespace Talmud.EachPriestAndHisBrother
open Catalog

def paragraph7 : List String := ["איש", "איש", "חולק", "ואפילו", "בעל", "מום", "ואין", "קטן", "חולק", "ואפילו", "תם"]
def paragraph8 : List String := ["ההוא", "מכל", "נפקא", "והא", "אפיקתיה", "לכדרבי", "יוסי", "ברבי", "יהודה", "אלא", "ההוא", "מוכל"]

def words : List String := paragraph7 ++ paragraph8
abbrev receivesShare (adult blemished : Bool) := adult
abbrev fromVekhol (kolUsedElsewhere : Bool) (vekhol : Bool) := !kolUsedElsewhere || vekhol

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 16).take 4 = ["לכדרבי", "יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 11 = ["איש", "איש", "חולק", "ואפילו", "בעל", "מום", "ואין", "קטן", "חולק", "ואפילו", "תם"]) ∧
    (receivesShare true b = true ∧ receivesShare false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 11).take 12 = ["ההוא", "מכל", "נפקא", "והא", "אפיקתיה", "לכדרבי", "יוסי", "ברבי", "יהודה", "אלא", "ההוא", "מוכל"]) ∧
    (fromVekhol true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.EachPriestAndHisBrother
