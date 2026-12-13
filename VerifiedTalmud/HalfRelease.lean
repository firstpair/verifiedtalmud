import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 41b:2-5. Rabba limits the dispute to documents. Rabbi allows half release there too, while money works for both.
MODEL: Model the stated whole and half cases. Exclude other fractions and alternative explanations.
-/
namespace Talmud.HalfRelease
open Catalog

def test (v : Person) (money whole : Prop) := money ∨ whole ∨ v=«rabi»

theorem dispute (m w : Prop) :
    (test «rabi» m w ∧ ¬(m ∨ w)) ↔ ¬m ∧ ¬w := by
  simp [test] at * <;> grind

theorem neutral (m w : Prop) (h : m ∨ w) :
    test «rabi» m w ∧ (m ∨ w) ∧ (m → test «rabi» m (¬w)) ∧ (w → test «rabi» (¬m) w) := by
  simp [test] at * <;> grind

end Talmud.HalfRelease
