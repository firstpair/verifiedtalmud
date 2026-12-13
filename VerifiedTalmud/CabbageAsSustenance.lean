import VerifiedTalmud.Catalog

namespace Talmud.CabbageAsSustenance
open Catalog

/- SOURCE: Berakhot 44b:9.
MODELING: Test Ashi's answer as exhibiting a cooked staple eligible under Akiva, not as claiming that every vegetable or even every cabbage meal qualifies. -/

def exampleCase (p : Person) (cooked : Prop) (cabbage : Prop) (staple : Prop) := p=«rav-ashi» ∧ cabbage ∧ cooked ∧ staple

def rule (p : Person) (cooked : Prop) (staple : Prop) (grace : Prop) := p=Person.akiva ∧ (cooked ∧ staple → grace)

theorem answerToImpossibility (cooked : Prop) (cabbage : Prop) (staple : Prop) (grace : Prop) : exampleCase «rav-ashi» cooked cabbage staple → rule Person.akiva cooked staple grace → grace ∧ ¬(cooked → ¬staple) := by
  unfold exampleCase rule at *
  grind

theorem removingTheStaplePremise (cooked : Prop) (cabbage : Prop) : cabbage → cooked → rule Person.akiva cooked False True ∧ rule Person.akiva cooked False False ∧ ¬exampleCase «rav-ashi» cooked cabbage False := by
  unfold exampleCase rule at *
  grind

end Talmud.CabbageAsSustenance
