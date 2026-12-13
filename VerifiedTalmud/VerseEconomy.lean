import VerifiedTalmud.Catalog

namespace Talmud.VerseEconomy
open Catalog

/- SOURCE: Sanhedrin 61a:1–3.
MODELING: Formalize Pappa’s distinction between an independently known item prohibition and the separate rule about the person. Spare denotes a verse available for further inference. -/

def availability (p : Person) (item : Prop) (person : Prop) (spare : Prop) := p=«rav-pappa» ∧ (spare → item ∧ person)

def narrow (item : Prop) (spare : Prop) := item → spare

theorem hiddenPremise (item : Prop) (person : Prop) (spare : Prop) : availability «rav-pappa» item person spare → narrow item spare → item → person := by
  unfold availability narrow at *
  grind

theorem negativeTest (item : Prop) (person : Prop) (spare : Prop) : item → ¬person → availability «rav-pappa» item person spare → ¬spare ∧ ¬narrow item spare := by
  unfold availability narrow at *
  grind

end Talmud.VerseEconomy
