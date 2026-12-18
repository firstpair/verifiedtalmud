import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MeasuredMidpoint
open Catalog
set_option autoImplicit false

/-! SOURCE Rav's four cubits. MODEL a point strictly within each
zone on the line segment, ignoring priority of arrival. -/
def near (p : Person) (unit distance : Nat) := p = «rav» ∧ distance < 4*unit

def attribution27 : List String := ["היכי", "דמי", "מחצה", "על", "מחצה", "אמר", "ר'", "שמואל", "בר", "רב", "יצחק", "כגון", "שהיו", "שניהן", "עומדין", "בארבע", "אמות"]
def attribution29 : List String := ["אלא", "אמר", "רב", "כהנא", "הכא", "בח'", "אמות", "מצומצמות", "עסקינן"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution27.drop 6).take 5 = ["ר'", "שמואל", "בר", "רב", "יצחק"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution29.drop 2).take 2 = ["רב", "כהנא"]) else
  false

theorem overlap (u d : Nat) :
    (participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rav-kahana-unspecified-bavli» = true) ∧
    ((∃ x, x ≤ d ∧ near «rav» u x ∧ near «rav» u (d-x)) ↔ d+1 < 8*u) := by
  refine ⟨by decide, ?_⟩
  simp only [near,true_and]
  constructor
  · rintro ⟨x,k⟩
    omega
  · intro h
    exact ⟨d+1-4*u,by omega⟩

theorem touching (u x : Nat) (h : x ≤ 8*u) :
    (participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rav-kahana-unspecified-bavli» = true) ∧
    ((¬near «rav» u x ∧ ¬near «rav» u (8*u-x)) ↔ x = 4*u) := by
  refine ⟨by decide, ?_⟩
  simp [near]
  omega

theorem finite_document (u a b : Nat) (k : b ≤ 8*u) :
    (participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rav-kahana-unspecified-bavli» = true) ∧
    ((near «rav» u a ∧ near «rav» u (8*u-b)) ↔ a < 4*u ∧ 4*u < b) := by
  refine ⟨by decide, ?_⟩
  simp [near]
  omega

end Talmud.MeasuredMidpoint
