import VerifiedTalmud.Catalog

namespace Talmud.MinorSupplement
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 7:2:4.
MODELING: Compare the initial conjunction with Yudan’s restriction of supplementation to Torah reading. This is a scope test, not a complete quorum rule. -/

def initial (minor : Prop) (scroll : Prop) := minor ∧ scroll

def qualified (p : Person) (minor : Prop) (reading : Prop) := p=«rabbi-yudan» ∧ minor ∧ reading

theorem misapplication (minor : Prop) (scroll : Prop) (reading : Prop) : initial minor scroll ∧ ¬qualified «rabbi-yudan» minor reading ↔ minor ∧ scroll ∧ ¬reading := by
  unfold initial qualified at *
  grind

theorem readingImpliesScroll (minor : Prop) (scroll : Prop) (reading : Prop) : (reading → scroll) → qualified «rabbi-yudan» minor reading → initial minor scroll := by
  unfold initial qualified at *
  grind

end Talmud.MinorSupplement
