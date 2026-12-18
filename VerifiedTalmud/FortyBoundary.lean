import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FortyBoundary
open Catalog

/- SOURCE: Yevamot 69b:9–11.
MODELING: Use one-based pregnancy days and Hisda’s reply limiting retrospective effects for teruma. Count days through recognition inclusive, assuming continuous consumption. This is a ritual classification. -/

def affected (p : Person) (d noticed : Nat) :=
 p=«rav-chisda» ∧ 40<d ∧ d≤noticed

def attribution11 : List String := ["אמר", "ליה", "אביי", "אי", "הכי", "אימא", "סיפא", "הוכר", "עוברה", "במעיה", "תהא", "מקולקלת", "למפרע", "מאי", "מקולקלת", "עד", "ארבעים"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution11.drop 0).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem existsDay (n : Nat) : (participant «abaye» = true) ∧
    ((∃ d, affected «rav-chisda» d n) ↔ 40<n) := by
  refine ⟨by decide, ?_⟩
  unfold affected
  constructor
  · rintro ⟨d,h⟩; grind
  · intro h; exact ⟨n,rfl,h,Nat.le_refl _⟩

theorem more (n k d : Nat) : (participant «abaye» = true) ∧
    (affected «rav-chisda» d (n+k) ∧ ¬affected «rav-chisda» d n ↔ n<d ∧ 40<d ∧ d≤n+k) := by
  refine ⟨by decide, ?_⟩
  unfold affected at *
  grind

end Talmud.FortyBoundary
