import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CoverMinimum
open Catalog
set_option autoImplicit false

def analogy (p : Person) (u f c : Nat) := p=«rav-huna» ∧ (u≤f ∧ f=c)

def attribution4 : List String := ["אמר", "רב", "אחא", "בר", "יעקב", "גמירי", "אין", "פני", "כרובים", "פחותין", "מטפח", "ורב", "הונא", "נמי", "מהכא", "גמיר"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((attribution4.drop 1).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem bound (u f c : Nat) (x : analogy «rav-huna» u f c) : (participant «rav-aha-b-yaakov» = true) ∧
    (u≤c ∧ (c=u ↔ f=u)) := by
  refine ⟨by decide, ?_⟩
  unfold analogy at *
  grind

theorem indeterminacy (u : Nat) : (participant «rav-aha-b-yaakov» = true) ∧
    (analogy «rav-huna» u u u ∧ analogy «rav-huna» u (u+1) (u+1) ∧ ¬ analogy «rav-huna» u u (u+1)) := by
  refine ⟨by decide, ?_⟩
  unfold analogy at *
  grind

end Talmud.CoverMinimum
