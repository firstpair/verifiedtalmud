import VerifiedTalmud.Catalog
/-! 20b:5–6. A true flag marks an oath about the future, “I will eat” or “I will not eat.” Oaths about the past are the vain ones. -/
namespace Talmud.FalseAndVainOaths
open Catalog

def paragraph5 : List String := ["ואף", "ר'", "יוחנן", "סבר", "לה", "להא", "דרבא", "דכי", "אתא", "רבין", "א\"ר", "יוחנן", "מבטא", "לא", "אוכל", "לך", "איסר", "לא", "אוכל", "לך", "שבועה"]
def paragraph6 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "רבי", "יוחנן", "אוכל", "ולא", "אוכל", "שקר", "ואזהרתיה", "מהכא", "(ויקרא", "יט,", "יב)", "לא", "תשבעו", "בשמי", "לשקר", "אכלתי", "ולא", "אכלתי", "שוא", "ואזהרתיה", "מהכא", "(שמות", "כ,", "ו)", "לא", "תשא", "את", "שם", "ה'", "אלהיך", "לשוא"]

def words : List String := paragraph5 ++ paragraph6
abbrev isFalseOath (future : Bool) := future
abbrev isVainOath (future : Bool) := !future

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 1 = ["דרבא"]) else
  if p = «ravin» then decide ((words.drop 9).take 1 = ["רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rav-dimi» then decide ((words.drop 24).take 1 = ["דימי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 28).take 4 = ["אוכל", "ולא", "אוכל", "שקר"]) ∧
    (isFalseOath f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 41).take 4 = ["אכלתי", "ולא", "אכלתי", "שוא"]) ∧
    (isFalseOath f ≠ isVainOath f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FalseAndVainOaths
