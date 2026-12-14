import VerifiedTalmud.Catalog
/-! 70b:2. Code benefit as two, harm as zero and neither as one, following Rav Pappa’s months. Nisan and Tishrei are neither of the two named seasons. -/
namespace Talmud.HopsSeasonEffect
open Catalog

def words : List String := ["וכשות", "שלא", "בזמנה", "תנא", "כשם", "שקשה", "שלא", "בזמנה", "כך", "יפה", "בזמנה", "אמר", "רב", "פפא", "זמנה", "תמוז", "שלא", "בזמנה", "טבת", "יומי", "ניסן", "ויומי", "תשרי", "לא", "מעלו", "ולא", "קשו:"]

abbrev effect (tammuz tevet : Bool) : Nat := if tammuz then 2 else if tevet then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 13).take 1 = ["פפא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 14).take 5 = ["זמנה", "תמוז", "שלא", "בזמנה", "טבת"]) ∧
    (effect true t = 2 ∧ effect false true = 0) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 19).take 8 = ["יומי", "ניסן", "ויומי", "תשרי", "לא", "מעלו", "ולא", "קשו:"]) ∧
    (effect a b = 1 ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HopsSeasonEffect
