import VerifiedTalmud.Catalog
/-! 113b:9–10. The first flag marks the pillow (otherwise the plow), the second nighttime. The creditor returns the pillow at night and the plow by day, which assumes the pledge is kept, not sold. Plain Rav Naḥman is taken as Rav Naḥman bar Ya’akov. Rabban Shimon ben Gamliel, the Tanna of the mishna (taken as Rabban Shimon ben Gamliel II), requires the daily return only through thirty days; afterward the pledge is sold in court. -/
namespace Talmud.PillowByNightPlowByDay
open Catalog

def paragraph9 : List String := ["תני", "תנא", "קמיה", "דרב", "נחמן", "כדרך", "שמסדרין", "בערכין", "כך", "מסדרין", "בבע\"ח", "א\"ל", "השתא", "זבוני", "מזבנינן", "ליה", "סדורי", "מסדרינן", "ליה", "ומי", "מזבנינן", "ליה", "והתנן", "מחזיר", "את", "הכר", "בלילה", "ואת", "המחרישה", "ביום"]
def paragraph10 : List String := ["תנא", "כרשב\"ג", "תנא", "קמיה", "והכי", "קאמר", "ליה", "השתא", "לרשב\"ג", "זבוני", "מזבנינן", "ליה", "סדורי", "מסדרינן", "ליה", "דתנן", "רשב\"ג", "אומר", "אף", "לעצמו", "אינו", "מחזיר", "אלא", "עד", "שלשים", "יום", "מכאן", "ואילך", "מוכרן", "בב\"ד"]

def words : List String := paragraph9 ++ paragraph10
abbrev returnedAt (pillow night : Bool) := pillow == night
abbrev returns (day : Nat) : Prop := day ≤ 30

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 3 = ["קמיה", "דרב", "נחמן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 46).take 2 = ["רשב\"ג", "אומר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 23).take 7 = ["מחזיר", "את", "הכר", "בלילה", "ואת", "המחרישה", "ביום"]) ∧
    (returnedAt true n = n ∧ returnedAt false n = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (d : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 52).take 4 = ["אלא", "עד", "שלשים", "יום"]) ∧
    (returns d ↔ d < 31) := by
  refine ⟨by decide, ?_⟩
  unfold returns
  omega

end Talmud.PillowByNightPlowByDay
