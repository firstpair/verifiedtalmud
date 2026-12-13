import VerifiedTalmud.Catalog

namespace Talmud.SubstituteVocabulary
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 1:1:6.
MODELING: Compare Yohanan’s closed earlier vocabulary with the answer also recognizing expressions chosen by later transmitters. Exclude entirely novel additions from both. -/

def initial (p : Person) (early : Prop) (novel : Prop) := p=«rabbi-yochanan-b-napacha» ∧ early ∧ ¬novel

def broader (early : Prop) (secondary : Prop) (novel : Prop) := (early ∨ secondary) ∧ ¬novel

theorem extensionLocus (early : Prop) (secondary : Prop) (novel : Prop) : broader early secondary novel ∧ ¬initial «rabbi-yochanan-b-napacha» early novel ↔ secondary ∧ ¬early ∧ ¬novel := by
  unfold initial broader at *
  grind

theorem noPrivateAddition (early : Prop) (secondary : Prop) (novel : Prop) : novel → ¬initial «rabbi-yochanan-b-napacha» early novel ∧ ¬broader early secondary novel := by
  unfold initial broader at *
  grind

end Talmud.SubstituteVocabulary
