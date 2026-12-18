import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RulerWidth
open Catalog
set_option autoImplicit false

def reaches (p : Person) (u d : Nat) := p=«rabbi-yochanan-b-napacha» ∧ u≤d

def questionAndExplanation := [(«rabbi-abahu», «rabbi-yochanan-b-napacha»), («rabbi-yaakov-yoke-width», «rabbi-yochanan-b-napacha»)]

theorem deficit (u d k : Nat) (h : d<u) : (questionAndExplanation.map Prod.snd = [«rabbi-yochanan-b-napacha»,«rabbi-yochanan-b-napacha»] ∧ questionAndExplanation.map Prod.fst = [«rabbi-abahu»,«rabbi-yaakov-yoke-width»]) ∧
    (reaches «rabbi-yochanan-b-napacha» u (d+k) ↔ u-d≤k) := by
  refine ⟨by decide, ?_⟩
  unfold reaches at *
  grind

theorem compare (u w d : Nat) (a : reaches «rabbi-yochanan-b-napacha» u d) (h : w<u) : (questionAndExplanation.map Prod.snd = [«rabbi-yochanan-b-napacha»,«rabbi-yochanan-b-napacha»] ∧ questionAndExplanation.map Prod.fst = [«rabbi-abahu»,«rabbi-yaakov-yoke-width»]) ∧
    (w<d ∧ ¬reaches «rabbi-yochanan-b-napacha» u w) := by
  refine ⟨by decide, ?_⟩
  unfold reaches at *
  grind

end Talmud.RulerWidth
