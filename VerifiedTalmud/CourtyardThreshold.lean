import VerifiedTalmud.Catalog

namespace Talmud.CourtyardThreshold
open Catalog

/- SOURCE: Berakhot 35b:11–12.
MODELING: Compare triggers for otherwise eligible produce. Do not infer additional rules from the historical account of entry routes. -/

def house (p : Person) (front : Prop) := p=«rabbi-yannai» ∧ front

def broader (p : Person) (front : Prop) (court : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (front ∨ court)

theorem onlyCourtyard (front : Prop) (court : Prop) : broader «rabbi-yochanan-b-napacha» front court ∧ ¬house «rabbi-yannai» front ↔ court ∧ ¬front := by
  unfold house broader at *
  grind

theorem avoidingBoth (front : Prop) (court : Prop) : ¬broader «rabbi-yochanan-b-napacha» front court ↔ ¬house «rabbi-yannai» front ∧ ¬court := by
  unfold house broader at *
  grind

end Talmud.CourtyardThreshold
