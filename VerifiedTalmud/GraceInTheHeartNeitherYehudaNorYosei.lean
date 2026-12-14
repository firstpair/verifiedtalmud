import VerifiedTalmud.Catalog
/-! 15b:7–9. Neither Rabbi Yehuda, who permits it even at the outset, nor Rabbi Yosei, who invalidates it even after the fact; the first flag marks after the fact, the second an audible blessing. Invalid even after the fact; the second flag marks audibility. -/
namespace Talmud.GraceInTheHeartNeitherYehudaNorYosei
open Catalog

def paragraph7 : List String := ["מני", "לא", "ר'", "יהודה", "ולא", "ר'", "יוסי", "אי", "ר'", "יהודה", "דיעבד", "אין", "לכתחלה", "לא", "אי", "ר'", "יוסי", "דיעבד", "נמי", "לא"]
def paragraph8 : List String := ["אלא", "מאי", "ר'", "יהודה", "ואפילו", "לכתחלה", "נמי", "אלא", "הא", "דתניא", "לא", "יברך", "אדם", "ברכת", "המזון", "בלבו", "ואם", "בירך", "יצא", "מני"]
def paragraph9 : List String := ["לא", "ר'", "יהודה", "ולא", "ר'", "יוסי", "אי", "רבי", "יהודה", "הא", "אמר", "אפי'", "לכתחלה", "נמי", "ואי", "ר'", "יוסי", "הא", "אמר", "אפי'", "דיעבד", "נמי", "לא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev valid (afterTheFact audible : Bool) := audible || afterTheFact
abbrev yoseiValid (afterTheFact audible : Bool) := audible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["יהודה", "ולא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 2 = ["יוסי", "אי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 30).take 9 = ["לא", "יברך", "אדם", "ברכת", "המזון", "בלבו", "ואם", "בירך", "יצא"]) ∧
    (valid true false = true ∧ yoseiValid a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 57).take 6 = ["הא", "אמר", "אפי'", "דיעבד", "נמי", "לא"]) ∧
    (yoseiValid d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GraceInTheHeartNeitherYehudaNorYosei
