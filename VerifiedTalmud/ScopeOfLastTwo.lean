import VerifiedTalmud.Catalog

namespace Talmud.ScopeOfLastTwo
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 6:2:5.
MODELING: Compare Lakish’s last-two restriction with Johanan’s full scope. Count one item per case without deciding the separate question about gleanings in motion. -/

def division (cases : Nat) (earlier : Nat) := cases=earlier+2

def restricted (p : Person) (affected : Nat) := p=«rabbi-shimon-b-lakish» ∧ affected=2

def inclusive (p : Person) (cases : Nat) (affected : Nat) := p=«rabbi-yochanan-b-napacha» ∧ affected=cases

theorem overlapCondition (cases : Nat) (earlier : Nat) (affected : Nat) : division cases earlier → inclusive «rabbi-yochanan-b-napacha» cases affected → (restricted «rabbi-shimon-b-lakish» affected ↔ earlier=0) := by
  unfold division restricted inclusive at *
  grind

theorem magnitude (cases : Nat) (earlier : Nat) (affected : Nat) : division cases earlier → restricted «rabbi-shimon-b-lakish» affected → (2*affected<cases ↔ earlier>2) := by
  unfold division restricted at *
  grind

end Talmud.ScopeOfLastTwo
