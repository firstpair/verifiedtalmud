import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 8:1:5. Yudan of Cappadocia contrasts two uses of “seed.” The reply contrasts ordinary usage with the wider wording in Leviticus 11:37.
MODEL: follow the Hebrew negative in the first clause. The English question reverses the two polarities. Test a context-sensitive reading.
-/
namespace Talmud.SeedVocabulary
open Catalog

def pair (v : Person) (narrow wide : Prop) :=
  v = «rebbi-yudan-from-kappadokia» ∧ ¬narrow ∧ wide

def readAs (expanded ordinary sown : Prop) := ordinary ∨ (expanded ∧ sown)

theorem exactDifference (ordinary sown : Prop) :
    pair «rebbi-yudan-from-kappadokia» (readAs False ordinary sown)
      (readAs True ordinary sown) ↔ ¬ordinary ∧ sown := by
  simp [pair,readAs]
  grind

theorem contextRequired (a b : Prop) (h : pair «rebbi-yudan-from-kappadokia» a b) :
    ¬∃ meaning : Prop, (meaning ↔ a) ∧ (meaning ↔ b) := by
  unfold pair at h
  grind

theorem direction (a b : Prop) :
    ¬ pair «rebbi-yudan-from-kappadokia» (readAs True a b) (readAs False a b) := by
  simp [pair,readAs]
  grind

end Talmud.SeedVocabulary
