import VerifiedTalmud.Catalog

namespace Talmud.ArkAccounts
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 6:1:3–4.
MODELING: Distinguish three exclusive sites as hypotheses. Test only what follows under this three-way restriction. -/

def eliez (p : Person) (exile : Prop) := p=Person.eliezer ∧ exile

def lakish (p : Person) (original : Prop) := p=«rabbi-shimon-b-lakish» ∧ original

def domain (exile : Prop) (original : Prop) (chamber : Prop) := (exile ∨ original ∨ chamber) ∧ ¬(exile ∧ original) ∧ ¬(chamber ∧ (original ∨ exile))

theorem whatExclusionLeaves (exile : Prop) (original : Prop) (chamber : Prop) : domain exile original chamber → ¬eliez Person.eliezer exile → (lakish «rabbi-shimon-b-lakish» original ↔ ¬chamber) := by
  unfold eliez lakish domain at *
  grind

theorem disputedThirdLocation (exile : Prop) (original : Prop) (chamber : Prop) : domain exile original chamber → (chamber ↔ ¬eliez Person.eliezer exile ∧ ¬lakish «rabbi-shimon-b-lakish» original) := by
  unfold eliez lakish domain at *
  grind

end Talmud.ArkAccounts
