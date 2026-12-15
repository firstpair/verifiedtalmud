import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 32a:11. The first flag says the voice is a man’s, the second that it is heard in the city. One relies on a man’s voice in the city or a woman’s voice in the field. The input is how many times the voice said “yes” or “no”. It must say it twice, “yes, yes” or “no, no”. -/
namespace Talmud.ManInTheCityWomanInTheField
open Catalog

def words : List String := ["ואמר", "ר'", "שפטיה", "אמר", "ר'", "יוחנן", "מנין", "שמשתמשין", "בבת", "קול", "שנאמר", "(ישעיהו", "ל,", "כא)", "ואזניך", "תשמענה", "דבר", "מאחריך", "לאמר", "והני", "מילי", "דשמע", "קל", "גברא", "במתא", "וקל", "איתתא", "בדברא", "והוא", "דאמר", "הין", "הין", "והוא", "דאמר", "לאו", "לאו"]

abbrev usableVoice (manVoice inCity : Bool) : Bool := manVoice == inCity
abbrev doubledAnswer (repeats : Nat) : Bool := repeats ≥ 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shefatya» then decide ((words.drop 1).take 2 = ["ר'", "שפטיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-shefatya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 7 = ["דשמע", "קל", "גברא", "במתא", "וקל", "איתתא", "בדברא"]) ∧
    (usableVoice a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-shefatya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 8 = ["והוא", "דאמר", "הין", "הין", "והוא", "דאמר", "לאו", "לאו"]) ∧
    (doubledAnswer 2 = true ∧ doubledAnswer 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ManInTheCityWomanInTheField
