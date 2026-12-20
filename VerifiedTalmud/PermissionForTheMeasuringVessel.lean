import VerifiedTalmud.Catalog
/-! 85a:3, 85a:4, 85a:5, 85a:6. Rabbi Abbahu reports Rabbi Yoḥanan’s permission condition. Given agreement to sell, varying permission changes this mode of acquisition precisely when goods enter the vessel. In an eligible location compare the buyer’s measure with a third party’s measure. The latter is assigned to the seller until filled. In the first case compare lifting with removal, in the second compare acceptance by the custodian with rental. Either alternative suffices in its own setting. Apply Rav Pappa’s reading of Rabbi Yoḥanan and Reish Lakish. Treat a permitted side lane as public in ordinary speech and compare a thoroughfare where setting down the vessel is forbidden. -/
namespace Talmud.PermissionForTheMeasuringVessel
open Catalog

def paragraph3 : List String := ["ה\"נ", "מסתברא", "דא\"ר", "אבהו", "א\"ר", "יוחנן", "כליו", "של", "אדם", "קונה", "לו", "בכל", "מקום", "שיש", "לו", "רשות", "להניחו", "יש", "לו", "רשות", "אין", "אין", "לו", "רשות", "לא", "ש\"מ"]
def paragraph4 : List String := ["תא", "שמע", "ארבע", "מדות", "במוכרין", "עד", "שלא", "נתמלאה", "מדה", "למוכר", "משנתמלאה", "מדה", "ללוקח", "בד\"א", "במדה", "שאינה", "של", "שניהן", "אבל", "אם", "היתה", "מדה", "של", "אחד", "מהן", "ראשון", "ראשון", "קנה"]
def paragraph5 : List String := ["במה", "דברים", "אמורים", "ברה\"ר", "ובחצר", "שאינה", "של", "שניהן", "אבל", "ברשות", "מוכר", "לא", "קנה", "עד", "שיגביהנה", "או", "עד", "שיוציאנה", "מרשותו", "ברשות", "לוקח", "כיון", "שקבל", "עליו", "מוכר", "קנה", "לוקח", "ברשות", "הלה", "המופקדים", "אצלו", "לא", "קנה", "עד", "שיקבל", "עליו", "או", "עד", "שישכור", "את", "מקומן"]
def paragraph6 : List String := ["קתני", "מיהא", "ברשות", "הרבים", "ובחצר", "שאינה", "של", "שניהן"]
def context85ap2 : List String := ["אמר", "רב", "פפא", "לא", "פליגי", "כאן", "ברה\"ר", "כאן", "בסימטא", "ואמאי", "קרו", "לה", "רה\"ר", "שאין", "רשות", "היחיד"]
def context85ap1 : List String := ["כליו", "של", "אדם", "קונה", "לו", "בכל", "מקום", "חוץ", "מרה\"ר", "ורבי", "יוחנן", "ור\"ש", "בן", "לקיש", "דאמרי", "תרוייהו", "אפילו", "ברה\"ר"]
def context85bp1 : List String := ["מאי", "לאו", "ברה\"ר", "ממש", "לא", "סימטא", "והא", "דומיא", "דחצר", "שאינה", "של", "שניהם", "קתני"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6

def viaVessel (allowed entered : Bool) := allowed && entered
def buyerTakes (buyerMeasure neutral full : Bool) := buyerMeasure || (neutral && full)
def inSellerPlace (lift exitPlace : Bool) := lift || exitPlace
def inDeposit (accepted leased : Bool) := accepted || leased

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 2 = ["דא\"ר", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rav-pappa» then decide ((context85ap2.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context85ap1.drop 11).take 3 = ["ור\"ש", "בן", "לקיש"]) else
  false

theorem access (entered : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 11 = ["כליו", "של", "אדם", "קונה", "לו", "בכל", "מקום", "שיש", "לו", "רשות", "להניחו"] ∧
     (words.drop 21).take 4 = ["אין", "לו", "רשות", "לא"]) ∧
    ((viaVessel true entered ≠ viaVessel false entered ↔ entered = true)) := by
  refine ⟨by decide, ?_⟩
  cases entered <;> decide

theorem eachPortion (full : Bool) :
    ((words.drop 31).take 8 = ["עד", "שלא", "נתמלאה", "מדה", "למוכר", "משנתמלאה", "מדה", "ללוקח"] ∧
     (words.drop 51).take 3 = ["ראשון", "ראשון", "קנה"]) ∧
    ((buyerTakes true false full ≠ buyerTakes false true full ↔ full = false)) := by
  refine ⟨by decide, ?_⟩
  cases full <;> decide

theorem premises (a b c d : Bool) :
    ((words.drop 63).take 10 = ["ברשות", "מוכר", "לא", "קנה", "עד", "שיגביהנה", "או", "עד", "שיוציאנה", "מרשותו"] ∧
     (words.drop 85).take 10 = ["לא", "קנה", "עד", "שיקבל", "עליו", "או", "עד", "שישכור", "את", "מקומן"]) ∧
    ((inSellerPlace a b = true ↔ a = true ∨ b = true) ∧ (inDeposit c d = true ↔ c = true ∨ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem alley (entered : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context85bp1.drop 0).take 6 = ["מאי", "לאו", "ברה\"ר", "ממש", "לא", "סימטא"] ∧
     (words.drop 95).take 8 = ["קתני", "מיהא", "ברשות", "הרבים", "ובחצר", "שאינה", "של", "שניהן"]) ∧
    (viaVessel true entered = entered ∧ viaVessel false entered = false) := by
  refine ⟨by decide, ?_⟩
  cases entered <;> decide

end Talmud.PermissionForTheMeasuringVessel
