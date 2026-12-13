import VerifiedTalmud.Catalog

namespace Talmud.TwoSundayBirths
open Catalog

/- SOURCE: Shabbat 156a:7–8.
MODELING: Rav Ashi cites his own career and Dimi's as opposite evidence from the same weekday. Encode one positive and one negative witness. Test the Gemara's final either-or as exclusion of mixed qualities for each person, without endorsing astrology. -/

def evidence (p : Person) (goodA : Prop) (badD : Prop) := p=«rav-ashi» ∧ goodA ∧ badD

def pureCase (goodA : Prop) (badA : Prop) := (goodA ∧ ¬badA) ∨ (badA ∧ ¬goodA)

theorem neitherUniformReading (goodA : Prop) (badA : Prop) (goodD : Prop) (badD : Prop) : evidence «rav-ashi» goodA badD → ¬(¬goodA ∧ ¬goodD) ∧ ¬(¬badA ∧ ¬badD) := by
  unfold evidence at *
  grind

theorem remainingRestriction (goodA : Prop) (badA : Prop) (goodD : Prop) (badD : Prop) : evidence «rav-ashi» goodA badD → (pureCase goodA badA ∧ pureCase goodD badD ↔ ¬badA ∧ ¬goodD) := by
  unfold evidence pureCase at *
  grind

end Talmud.TwoSundayBirths
