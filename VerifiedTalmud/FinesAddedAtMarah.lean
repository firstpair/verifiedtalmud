import VerifiedTalmud.Catalog
/-! 56b:18–19. The first flag marks a law already binding on the descendants of Noah, the second the laws of fines. If the mitzva given at Marah only repeated the courts commanded to Noah’s descendants, nothing would have been added. The flags are as before. Rava says the mitzva at Marah concerned the laws of fines, which were new to Israel. -/
namespace Talmud.FinesAddedAtMarah
open Catalog

def paragraph18 : List String := ["אי", "הכי", "מאי", "והוסיפו", "עליהן", "דינין"]
def paragraph19 : List String := ["אלא", "אמר", "רבא", "לא", "נצרכה", "אלא", "לדיני", "קנסות", "אכתי", "והוסיפו", "בדינין", "מיבעי", "ליה"]

def words : List String := paragraph18 ++ paragraph19
abbrev newAtMarah (alreadyNoahide fines : Bool) := !alreadyNoahide || fines

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["אי", "הכי", "מאי", "והוסיפו", "עליהן"]) ∧
    (newAtMarah true false = false ∧ newAtMarah false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 5 = ["לא", "נצרכה", "אלא", "לדיני", "קנסות"]) ∧
    (newAtMarah true true = true ∧ newAtMarah a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FinesAddedAtMarah
