import VerifiedTalmud.Catalog
/-! 69b:13–14. The flags record Rabbi Yoḥanan’s statement that the pious and Rabbi Dosa said one thing, and that Rabbi Meir’s view fits the teaching. The text cites the added fifth to show that redemption lies in the owner’s domain. The figures four and one illustrate a fifth reckoned on the total. -/
namespace Talmud.RedemptionFifthInHisDomain
open Catalog

def paragraph13 : List String := ["אמר", "רבא", "אי", "לאו", "דא\"ר", "יוחנן", "צנועין", "ורבי", "דוסא", "אמרו", "דבר", "אחד", "הוה", "אמינא", "מאן", "תנא", "צנועין", "ר\"מ", "היא"]
def paragraph14 : List String := ["לאו", "אמר", "ר\"מ", "מעשר", "ממון", "גבוה", "הוא", "ואפילו", "הכי", "לענין", "פדייה", "אוקמיה", "רחמנא", "ברשותיה", "דכתיב", "(ויקרא", "כז,", "לא)", "ואם", "גאל", "יגאל", "איש", "ממעשרו", "חמשיתו", "יוסף", "עליו"]

def words : List String := paragraph13 ++ paragraph14
abbrev toMeir (yohananEquates meirFits : Bool) := !yohananEquates && meirFits

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אמר", "רבא", "אי", "לאו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["יוחנן", "צנועין"]) else
  if p = «rabbi-dosa» then decide ((words.drop 7).take 2 = ["ורבי", "דוסא"]) else
  false

theorem textualCase (y m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-dosa» = true ∧
     (words.drop 6).take 6 = ["צנועין", "ורבי", "דוסא", "אמרו", "דבר", "אחד"]) ∧
    (toMeir y m = true ↔ y = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases m <;> decide

theorem consequence (p f : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-dosa» = true ∧
     (words.drop 42).take 3 = ["חמשיתו", "יוסף", "עליו"]) ∧
    (p = 4 → f = 1 → p + f = 5 ∧ 5 * f = p + f) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RedemptionFifthInHisDomain
