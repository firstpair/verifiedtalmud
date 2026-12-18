import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HandfulBounds
open Catalog

/- SOURCE: Menachot 11a:8–10.
MODELING: Represent the two verbal constraints on the handful in Rav’s reported setting by an upper capacity and a fullness lower bound in integral units. -/

def measure (a : Person) (q c : Nat) := a=rav ∧ q≤c ∧ c≤q

def attribution8 : List String := ["היכי", "עביד", "אמר", "רב", "זוטרא", "בר", "טוביה", "אמר", "רב", "חופה", "שלש", "אצבעותיו", "עד", "שמגיע", "על", "פס", "ידו", "וקומץ"]

def participant (p : Person) : Bool :=
  if p = «rav-zutra-b-tuviah» then decide ((attribution8.drop 2).take 5 = ["אמר", "רב", "זוטרא", "בר", "טוביה"]) else
  false

theorem uniqueQuantity (portion : Nat) (capacity : Nat) : (participant «rav-zutra-b-tuviah» = true) ∧
    (measure rav portion capacity → ∀ n : Nat, measure rav n capacity → n=portion) := by
  refine ⟨by decide, ?_⟩
  unfold measure at *
  grind

theorem independentConstraints (capacity : Nat) : (participant «rav-zutra-b-tuviah» = true) ∧
    (0<capacity → capacity-1≤capacity ∧ ¬measure rav (capacity-1) capacity ∧ capacity≤capacity+1 ∧ ¬measure rav (capacity+1) capacity) := by
  refine ⟨by decide, ?_⟩
  unfold measure at *
  grind

end Talmud.HandfulBounds
