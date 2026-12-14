import VerifiedTalmud.Catalog
/-! 85b:15–16. Count two kinds of meat, the omer surplus, the two loaves and the showbread, then the meal-offering remainders and the incense. The flag records that they are still attached to the offering. -/
namespace Talmud.AttachedPartsAscend
open Catalog

def paragraph15 : List String := ["מתני׳", "ואלו", "אם", "עלו", "ירדו", "בשר", "קדשי", "קדשים", "ובשר", "קדשים", "קלים", "ומותר", "העומר", "ושתי", "הלחם", "ולחם", "הפנים", "ושירי", "מנחות", "והקטורת"]
def paragraph16 : List String := ["הצמר", "שבראשי", "כבשים", "ושער", "שבזקן", "תישים", "והעצמות", "והגידים", "והקרנים", "והטלפים", "בזמן", "שהם", "מחוברים", "יעלו", "שנאמר", "(ויקרא", "א,", "ט)", "והקטיר", "הכהן", "את", "הכל", "פירשו", "לא", "יעלו", "שנאמר", "(דברים", "יב,", "כז)", "ועשית", "עולותיך", "הבשר", "והדם:"]

def words : List String := paragraph15 ++ paragraph16
abbrev ascends (attached : Bool) := attached

theorem textualCase (m b r : Nat) :
    ((words.drop 5).take 15 = ["בשר", "קדשי", "קדשים", "ובשר", "קדשים", "קלים", "ומותר", "העומר", "ושתי", "הלחם", "ולחם", "הפנים", "ושירי", "מנחות", "והקטורת"]) ∧
    (m = 2 → b = 3 → r = 2 → m + b + r = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    ((words.drop 30).take 4 = ["בזמן", "שהם", "מחוברים", "יעלו"] ∧
     (words.drop 42).take 3 = ["פירשו", "לא", "יעלו"]) ∧
    (ascends a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AttachedPartsAscend
