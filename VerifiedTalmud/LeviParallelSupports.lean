import VerifiedTalmud.Catalog
/-! 7b:11–13. Count the two introductory claims and the return to the first report. The last occurrence of Levi’s formula precedes the refusal to give. The later support for Rav Naḥman bar Yitzḥak follows the refusal and precedes the permission to benefit. -/
namespace Talmud.LeviParallelSupports
open Catalog

def paragraph11 : List String := ["תני", "לוי", "כוותיה", "דרב", "תני", "לוי", "כוותיה", "דר\"נ", "בר", "יצחק", "תני", "לוי", "כוותיה", "דרב", "האשה", "שיוצאה", "ליהרג", "ואמרה", "תנו", "שערי", "לבתי", "נותנין", "מתה", "אין", "נותנין", "מפני", "שהמת", "אסור", "בהנאה"]
def paragraph12 : List String := ["פשיטא", "אלא", "שנויי", "המת", "אסור", "בהנאה"]
def paragraph13 : List String := ["תניא", "כוותיה", "דרב", "נחמן", "בר", "יצחק", "האשה", "שמתה", "נהנין", "בשערה", "בהמה", "שנהרגה", "אסורה", "בהנאה", "ומה", "הפרש", "בין", "זה", "לזה", "זו", "מיתתה", "אוסרתה", "וזו", "גמר", "דינה", "אוסרתה:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 0).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 1 = ["דרב"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 38).take 1 = ["נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 4 = ["תני", "לוי", "כוותיה", "דרב"] ∧
     (words.drop 4).take 6 = ["תני", "לוי", "כוותיה", "דר\"נ", "בר", "יצחק"]) ∧
    (hits = [0, 4, 10]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 22).take 3 = ["מתה", "אין", "נותנין"] ∧
     (words.drop 35).take 6 = ["תניא", "כוותיה", "דרב", "נחמן", "בר", "יצחק"] ∧
     (words.drop 43).take 2 = ["נהנין", "בשערה"]) ∧
    (hits.getLast?.getD 0 < 22 ∧ 22 < 35 ∧ 35 < 43) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviParallelSupports
