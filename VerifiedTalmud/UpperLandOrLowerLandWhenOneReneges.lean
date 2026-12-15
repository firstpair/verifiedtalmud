import VerifiedTalmud.Catalog
/-! 77b:7–8. The flag marks that the seller reneged; the number ranks land, 3 for superior and 1 for inferior. If the seller reneges, the buyer collects from superior land; if the buyer reneges, the seller pays him from inferior land. The first flag marks a deed stating that the seller is owed the remaining eight hundred zuz, the second full payment. With such a deed the buyer acquires and repays the rest even years later. רשב"ג in a baraita is taken to be Rabban Shimon ben Gamliel of the Mishnah, rabban-shimon-b-gamliel-(ii). -/
namespace Talmud.UpperLandOrLowerLandWhenOneReneges
open Catalog

def paragraph7 : List String := ["רצה", "אומר", "לו", "תן", "לי", "מעותי", "או", "תן", "לי", "קרקע", "כנגד", "מעותי", "מהיכן", "מגביהו", "מן", "העידית", "ובזמן", "שלוקח", "חוזר", "בו", "יד", "מוכר", "על", "העליונה", "רצה", "אומר", "לו", "הילך", "מעותיך", "רצה", "אומר", "הילך", "קרקע", "כנגד", "מעותיך", "מהיכן", "מגביהו", "מן", "הזיבורית"]
def paragraph8 : List String := ["רשב\"ג", "אומר", "מלמדין", "אותן", "שלא", "יחזרו", "כיצד", "כותב", "לו", "אני", "פלוני", "בן", "פלוני", "מכרתי", "שדה", "פלונית", "לפלוני", "באלף", "זוז", "ונתן", "לי", "מהם", "מאתים", "זוז", "והריני", "נושה", "בו", "ח'", "מאות", "זוז", "קנה", "ומחזיר", "לו", "את", "השאר", "אפי'", "לאחר", "כמה", "שנים"]

def words : List String := paragraph7 ++ paragraph8
abbrev landQuality (sellerReneges : Bool) : Nat := if sellerReneges then 3 else 1
abbrev acquiresWithDebt (deedWithDebt paidAll : Bool) : Bool := deedWithDebt || paidAll

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 39).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 6 = ["מן", "העידית", "ובזמן", "שלוקח", "חוזר", "בו"]) ∧
    (landQuality true = 3 ∧ landQuality false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 41).take 4 = ["מלמדין", "אותן", "שלא", "יחזרו"]) ∧
    (acquiresWithDebt true p = true ∧ acquiresWithDebt false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.UpperLandOrLowerLandWhenOneReneges
