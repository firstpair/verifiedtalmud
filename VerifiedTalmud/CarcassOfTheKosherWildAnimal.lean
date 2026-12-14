import VerifiedTalmud.Catalog
/-! 70b:12–15. Three cases had been learned: the kosher and the non-kosher domesticated animal and the non-kosher wild animal. Only the kosher wild animal remained. The second flag marks the rule that the wild animal is included in the term for the domesticated one, so the verse about a domesticated animal covers every case. -/
namespace Talmud.CarcassOfTheKosherWildAnimal
open Catalog

def paragraph12 : List String := ["תניא", "אמר", "ר'", "יונתן", "נמתי", "לו", "לבן", "עזאי", "למדנו", "נבלת", "בהמה", "טהורה", "שמטמאה", "ונבלת", "בהמה", "טמאה", "שמטמאה", "נבלת", "חיה", "טמאה", "שמטמאה"]
def paragraph13 : List String := ["נבלת", "חיה", "טהורה", "לא", "למדנו", "מנין", "נם", "לי", "כל", "הולך", "על", "כפיו", "בכל", "החיה", "ההולכת"]
def paragraph14 : List String := ["נמתי", "לו", "וכי", "נאמר", "וכל", "חיה", "והלא", "לא", "נאמר", "אלא", "בכל", "החיה", "למהלכי", "כפים", "בחיה", "הוא", "דאתא", "נם", "לי", "ומה", "ישמעאל", "אומר", "בדבר", "הזה"]
def paragraph15 : List String := ["נמתי", "לו", "(ויקרא", "יא,", "לט)", "וכי", "ימות", "מן", "הבהמה", "זו", "בהמה", "טמאה", "אשר", "היא", "לכם", "לאכלה", "זו", "בהמה", "טהורה", "למדנו", "חיה", "בכלל", "בהמה", "ובהמה", "בכלל", "חיה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev learned (domesticated kosher : Bool) := domesticated || !kosher
abbrev covered (domesticated wildIncluded : Bool) := domesticated || wildIncluded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 3).take 5 = ["יונתן", "נמתי", "לו", "לבן", "עזאי"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 6).take 2 = ["לבן", "עזאי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 56).take 4 = ["ישמעאל", "אומר", "בדבר", "הזה"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 21).take 5 = ["נבלת", "חיה", "טהורה", "לא", "למדנו"]) ∧
    (learned true k = true ∧ learned false false = true ∧ learned false true = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 79).take 7 = ["למדנו", "חיה", "בכלל", "בהמה", "ובהמה", "בכלל", "חיה"]) ∧
    (covered d true = true ∧ covered false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CarcassOfTheKosherWildAnimal
