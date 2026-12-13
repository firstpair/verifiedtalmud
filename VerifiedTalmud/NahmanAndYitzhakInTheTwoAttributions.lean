import VerifiedTalmud.Catalog
/-! 54a:2. The opening patronymic uses the connecting word twice, with one given name between the two occurrences. Both precede the mention of Nahman. The parenthetical marker follows the opening location and immediately precedes the oath and report of Rav’s practice. The parentheses are retained as witness text. -/
namespace Talmud.NahmanAndYitzhakInTheTwoAttributions
open Catalog

def words : List String := ["יתיב", "רב", "יצחק", "בר", "שמואל", "בר", "מרתא", "קמיה", "דרב", "נחמן", "ויתיב", "וקאמר", "דרוסה", "שאמרו", "צריכה", "בדיקה", "כנגד", "בני", "מעיים", "(ר\"נ", "אמר)", "האלהים", "מורי", "בה", "רב", "מכפא", "ועד", "אטמא"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 3).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-shmuel-b-marta» then decide ((words.drop 1).take 6 = ["רב", "יצחק", "בר", "שמואל", "בר", "מרתא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 8).take 2 = ["דרב", "נחמן"]) else
  if p = «rav» then decide ((words.drop 22).take 3 = ["מורי", "בה", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["יתיב", "רב", "יצחק", "בר", "שמואל", "בר", "מרתא"] ∧
     (words.drop 7).take 3 = ["קמיה", "דרב", "נחמן"]) ∧
    (hits = [3,5] ∧ hits.getLast?.getD 0 < 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 3 = ["קמיה", "דרב", "נחמן"] ∧
     (words.drop 19).take 2 = ["(ר\"נ", "אמר)"] ∧
     (words.drop 22).take 3 = ["מורי", "בה", "רב"]) ∧
    (7 + 3 < 19 ∧ 19 + 3 = 22) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NahmanAndYitzhakInTheTwoAttributions
