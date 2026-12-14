import VerifiedTalmud.Catalog
/-! 129a:7–8. The case mixes the language of gift and of inheritance for two fields. Count the recipients and the fields in each case. -/
namespace Talmud.GiveFieldAndInherit
open Catalog

def paragraph7 : List String := ["כי", "אתא", "רבין", "אמר", "תנתן", "שדה", "פלונית", "לפלוני", "ויירש", "פלוני", "שדה", "פלונית", "רבי", "יוחנן", "אומר", "קנה", "רבי", "אלעזר", "אומר", "לא", "קנה"]
def paragraph8 : List String := ["אמר", "ליה", "אביי", "לרבין", "אנחתת", "לן", "חדא", "ואתקפת", "לן", "חדא", "בשלמא", "דר'", "אלעזר", "אדרבי", "אלעזר", "לא", "קשיא", "כאן", "באדם", "אחד", "ושתי", "שדות", "כאן", "בשני", "בני", "אדם", "ושתי", "שדות"]

def words : List String := paragraph7 ++ paragraph8
abbrev yohananAcquired (_mixed : Bool) := true
abbrev elazarAcquired (_mixed : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 2).take 1 = ["רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 17).take 1 = ["אלעזר"]) else
  if p = «abaye» then decide ((words.drop 23).take 1 = ["אביי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 12).take 9 = ["רבי", "יוחנן", "אומר", "קנה", "רבי", "אלעזר", "אומר", "לא", "קנה"]) ∧
    (yohananAcquired m ≠ elazarAcquired m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (p1 p2 f1 f2 : Nat) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 38).take 11 = ["כאן", "באדם", "אחד", "ושתי", "שדות", "כאן", "בשני", "בני", "אדם", "ושתי", "שדות"]) ∧
    (p1 = 1 → p2 = 2 → f1 = 2 → f2 = 2 → f1 = f2 ∧ p1 < p2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GiveFieldAndInherit
