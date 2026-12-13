import VerifiedTalmud.Catalog

namespace Talmud.AlreadyOnRamp
open Catalog

/- SOURCE: Zevachim 77b:1–2.
MODELING: Compare the retrospective rule in Rabbi Akiva's case with an initial permission. Take Rav Pappa's ramp explanation to put the mixture within the ascent condition. Test the objection that this does not distinguish an unmixed case at the same stage. -/

def retrospective (p : Person) (ascended : Prop) (retain : Prop) := p=Person.akiva ∧ (ascended → retain)

def rampCase (p : Person) (ascended : Prop) (mixed : Prop) := p=«rav-pappa» ∧ mixed ∧ ascended

theorem requiredRetention (ascended : Prop) (retain : Prop) (initiate : Prop) (mixed : Prop) : rampCase «rav-pappa» ascended mixed → retrospective Person.akiva ascended retain → ¬initiate → retain ∧ ¬(retain → initiate) := by
  unfold retrospective rampCase at *
  grind

theorem mixtureNotNecessaryUnderThisAnswer (ascended : Prop) (retain : Prop) (mixed : Prop) : ¬mixed → ascended → retrospective Person.akiva ascended retain → retain ∧ ¬(retain → mixed) := by
  unfold retrospective at *
  grind

end Talmud.AlreadyOnRamp
