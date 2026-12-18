import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StudyTotals
open Catalog

/- SOURCE: Taanit 8a:3.
MODELING: Compare the reported fortyfold and twenty-fourfold reviews on repeated study units before the two teachers. Use the teachers to identify the two settings without deciding which Rav Adda bar Ahava is meant. -/

def reviews (teacher : Person) (n : Nat) := if teacher=«rabbi-yochanan-b-napacha» then 40*n else 24*n

def attribution3 : List String := ["כי", "הא", "דריש", "לקיש", "הוה", "מסדר", "מתני'", "ארבעין", "זמנין", "כנגד", "מ'", "יום", "שניתנה", "תורה", "ועייל", "לקמיה", "דר'", "יוחנן", "רב", "אדא", "בר", "אהבה", "מסדר", "מתני'", "עשרין", "וארבע", "זמנין", "כנגד", "תורה", "נביאים", "וכתובים", "ועייל", "לקמיה", "דרבא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((attribution3.drop 2).take 2 = ["דריש", "לקיש"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution3.drop 18).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem ratio (m n : Nat) : (participant «rabbi-shimon-b-lakish» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true) ∧
    (reviews «rabbi-yochanan-b-napacha» m = reviews rava n ↔ 5*m=3*n) := by
  refine ⟨by decide, ?_⟩
  have h : rava ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [reviews,h] <;> omega

theorem least (m n : Nat) (hm : 0<m) (e : reviews «rabbi-yochanan-b-napacha» m = reviews rava n) : (participant «rabbi-shimon-b-lakish» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true) ∧
    (reviews «rabbi-yochanan-b-napacha» 3 = reviews rava 5 ∧ 120≤reviews «rabbi-yochanan-b-napacha» m) := by
  refine ⟨by decide, ?_⟩
  have h : rava ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [reviews,h] at * <;> omega

end Talmud.StudyTotals
