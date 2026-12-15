import VerifiedTalmud.Catalog
/-! 60a:13–15. The flags mark a complete altar and eating “beside the altar”. Only when the altar is whole may one eat. Rabbi Elazar is the Amora Rabbi Elazar ben Pedat. The flags mark a meal offering remainder, offerings of the most sacred order, and offerings of lesser sanctity. Abaye derives the last from Rabbi Yosei’s exposition, so all three are covered. -/
namespace Talmud.DamagedAltarAndTheRemainder
open Catalog

def paragraph13 : List String := ["אמר", "רבי", "אלעזר", "מזבח", "שנפגם", "אין", "אוכלין", "בגינו", "שירי", "מנחה", "שנאמר", "(ויקרא", "י,", "יב)", "ואכלוה", "מצות", "אצל", "המזבח", "וכי", "אצל", "המזבח", "אכלוה", "אלא", "בזמן", "שהוא", "שלם", "ולא", "בזמן", "שהוא", "חסר"]
def paragraph14 : List String := ["אשכחן", "שירי", "מנחה", "קדשי", "קדשים", "מנלן", "ת\"ל", "קדש", "קדשים"]
def paragraph15 : List String := ["קדשים", "קלים", "מנין", "אמר", "אביי", "אתיא", "מדרשא", "דר'", "יוסי", "דתניא", "ר'", "יוסי", "אומר", "ג'", "דברים", "משום"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev mayEat (altarComplete besideAltar : Bool) : Bool := altarComplete && besideAltar
abbrev covered (mealRemainder mostHoly lesserHoly : Bool) : Bool := mealRemainder || mostHoly || lesserHoly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  if p = «abaye» then decide ((words.drop 43).take 1 = ["אביי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 47).take 1 = ["יוסי"]) else
  false

theorem textualCase (c b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 22).take 8 = ["אלא", "בזמן", "שהוא", "שלם", "ולא", "בזמן", "שהוא", "חסר"]) ∧
    (mayEat c b = true ↔ c = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem consequence (m h l : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 39).take 9 = ["קדשים", "קלים", "מנין", "אמר", "אביי", "אתיא", "מדרשא", "דר'", "יוסי"]) ∧
    (covered m h l = false ↔ m = false ∧ h = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases h <;> cases l <;> decide

end Talmud.DamagedAltarAndTheRemainder
