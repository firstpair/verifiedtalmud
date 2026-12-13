import VerifiedTalmud.Catalog

namespace Talmud.TriangularExtension
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 2:5:2.
MODELING: Compare Lakish's report from Hezekiah on an extension from a ruin with Yohanan's restriction. Treat an ordinary wedge as admissible under both accounts. -/

def broad (p : Person) (wedge : Prop) (allowed : Prop) := p=«rabbi-shimon-b-lakish» ∧ (allowed ↔ wedge)

def narrow (p : Person) (wedge : Prop) (ruin : Prop) (allowed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (allowed ↔ wedge ∧ ¬ruin)

theorem uniqueException (wedge : Prop) (ruin : Prop) (allowed : Prop) : broad «rabbi-shimon-b-lakish» wedge allowed → (¬narrow «rabbi-yochanan-b-napacha» wedge ruin allowed ↔ wedge ∧ ruin) := by
  unfold broad narrow at *
  grind

theorem reconstructingAPositive (wedge : Prop) (ruin : Prop) (allowed : Prop) : narrow «rabbi-yochanan-b-napacha» wedge ruin allowed → allowed → ¬ruin ∧ broad «rabbi-shimon-b-lakish» wedge allowed := by
  unfold broad narrow at *
  grind

end Talmud.TriangularExtension
