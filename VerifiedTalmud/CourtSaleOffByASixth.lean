import VerifiedTalmud.Catalog
/-! 100b:7–8. Values are in any unit: 60 sold for 50 is a sixth too low. The flag records an announcement, the letter of inspection. The latter clause speaks of a sale after an announcement, which stands even at twice or half the value. -/
namespace Talmud.CourtSaleOffByASixth
open Catalog

def paragraph7 : List String := ["איתיביה", "רב", "אשי", "לאמימר", "שום", "הדיינין", "שפחתו", "שתות", "או", "הותירו", "שתות", "מכרן", "בטל", "הא", "שוה", "בשוה", "מכרן", "קיים", "מאי", "לאו", "דלא", "אכרוז", "לא", "בדאכרוז"]
def paragraph8 : List String := ["הא", "מדסיפא", "בדאכרוז", "הוי", "רישא", "בדלא", "אכרוז", "דקתני", "סיפא", "אם", "עשו", "אגרת", "בקורת", "אפי'", "מכרו", "שוה", "מנה", "במאתים", "או", "שוה", "מאתים", "במנה", "מכרן", "קיים"]

def words : List String := paragraph7 ++ paragraph8
def deviation (worth price : Nat) : Nat := if worth ≤ price then price - worth else worth - price
def courtSaleStands (announced : Bool) (worth price : Nat) : Bool := announced || decide (6 * deviation worth price < worth)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["איתיביה", "רב", "אשי"]) else
  if p = «amemar» then decide ((words.drop 3).take 1 = ["לאמימר"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 6).take 7 = ["שפחתו", "שתות", "או", "הותירו", "שתות", "מכרן", "בטל"]) ∧
    (courtSaleStands false 60 50 = false ∧ courtSaleStands false 60 70 = false ∧ courtSaleStands false 60 60 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 39).take 9 = ["שוה", "מנה", "במאתים", "או", "שוה", "מאתים", "במנה", "מכרן", "קיים"]) ∧
    (courtSaleStands true 100 200 = true ∧ courtSaleStands true 200 100 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtSaleOffByASixth
