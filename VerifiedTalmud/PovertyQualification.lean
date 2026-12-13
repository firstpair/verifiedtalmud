import VerifiedTalmud.Catalog

namespace Talmud.PovertyQualification
open Catalog

/- SOURCE: Shabbat 151b:13.
MODELING: Compare the literal and narrowed readings of Rav Yosef's maxim. Treat going door to door for support as a form of poverty. These are implications inside the discussion, not empirical predictions. -/

def literal (p : Person) (scholar : Prop) (poor : Prop) := p=«rav-yosef-b-chiyya» ∧ (scholar → ¬poor)

def narrowed (p : Person) (scholar : Prop) (solicits : Prop) := p=«rav-yosef-b-chiyya» ∧ (scholar → ¬solicits)

theorem observationSeparatingReadings (scholar : Prop) (poor : Prop) (solicits : Prop) : narrowed «rav-yosef-b-chiyya» scholar solicits ∧ ¬literal «rav-yosef-b-chiyya» scholar poor ↔ scholar ∧ poor ∧ ¬solicits := by
  unfold literal narrowed at *
  grind

theorem dependencyOnTheMeaningOfNeed (scholar : Prop) (poor : Prop) (solicits : Prop) : literal «rav-yosef-b-chiyya» scholar poor ∧ ¬narrowed «rav-yosef-b-chiyya» scholar solicits ↔ scholar ∧ ¬poor ∧ solicits := by
  unfold literal narrowed at *
  grind

end Talmud.PovertyQualification
