import VerifiedTalmud.Catalog

namespace Talmud.SkinParaphrases
open Catalog

/- SOURCE: Shabbat 107b:1.
MODELING: Compare Abaye and Rava's restrictive paraphrases in impurity only. Read each 'only' as a necessary condition, and then test the assumption of complementary categories. -/

def ab (p : Person) (listed : Prop) (separate : Prop) := p=abaye ∧ (separate → ¬listed)

def rv (p : Person) (listed : Prop) (likeFlesh : Prop) := p=rava ∧ (likeFlesh → listed)

theorem completeClassification (listed : Prop) (separate : Prop) (likeFlesh : Prop) : (separate ↔ ¬likeFlesh) → (ab abaye listed separate ∧ rv rava listed likeFlesh ↔ (likeFlesh ↔ listed)) := by
  unfold ab rv at *
  grind

theorem inconsistentMarkers (listed : Prop) (separate : Prop) (likeFlesh : Prop) : separate → likeFlesh → (ab abaye listed separate ↔ ¬listed) ∧ (rv rava listed likeFlesh ↔ listed) := by
  unfold ab rv at *
  grind

end Talmud.SkinParaphrases
