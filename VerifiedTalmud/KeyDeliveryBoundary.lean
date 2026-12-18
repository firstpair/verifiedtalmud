import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 4a:10. Rav Nahman bar Yitzhak answers from the ordering of key delivery and the onset of the fourteenth.
MODEL: Times are strictly ordered. The flag identifies the tenant rather than landlord as the one to search. Ignore exact coincidence.
-/
namespace Talmud.KeyDeliveryBoundary
open Catalog

def test (v : Person) (t : Prop) (k f : Nat) := v=«rav-nahman-b-yitzhak» ∧ ((t ∧ k<f ∨ ¬t ∧ f<k))

def attribution10 : List String := ["התם", "הא", "אמר", "רב", "משרשיא", "מזוזה", "חובת", "הדר", "היא", "הכא", "מאי", "אמר", "להו", "רב", "נחמן", "בר", "יצחק", "תנינא", "המשכיר", "בית", "לחברו", "אם", "עד", "שלא", "מסר", "לו", "מפתחות", "חל", "ארבעה", "עשר", "על", "המשכיר", "לבדוק", "ואם", "משמסר", "לו", "מפתחות", "חל", "ארבעה", "עשר", "על", "השוכר", "לבדוק"]

def participant (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((attribution10.drop 3).take 2 = ["רב", "משרשיא"]) else
  false

theorem criterion (k f : Nat) :
    (participant «rav-mesharshiya» = true) ∧
    ((test «rav-nahman-b-yitzhak» True k f ∨ test «rav-nahman-b-yitzhak» False k f) ↔ k≠f) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (k f d : Nat) (h : test «rav-nahman-b-yitzhak» True k f) :
    (participant «rav-mesharshiya» = true) ∧
    (test «rav-nahman-b-yitzhak» False (k+d) f ↔ f-k<d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.KeyDeliveryBoundary
