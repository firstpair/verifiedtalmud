import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 63a:18. Rav Naḥman bar Yitzḥak invokes the right-hand rewards. The accompanying exposition includes wealth and honor on both sides but length of days on the right alone.
MODEL: Track only benefits listed as promised. Do not treat absence of a promise as a prediction. Leave the alternative transmission of the exposition open.
-/
namespace Talmud.TorahRewardComponents
open Catalog

def test (v : Person) (right wealth honor length : Prop) := v=«rav-nahman-b-yitzhak» ∧ wealth ∧ honor ∧ (length ↔ right)

theorem criterion (w h l : Prop) :
    (∃ r : Prop, test «rav-nahman-b-yitzhak» r w h l) ↔ w ∧ h := by
  constructor
  · rintro ⟨r,k⟩
    simp [test] at k <;> grind
  · intro k
    exact ⟨l,by simp [test,k.1,k.2]⟩

theorem boundary (r s w h a b : Prop) (h₁ : test «rav-nahman-b-yitzhak» r w h a) (h₂ : test «rav-nahman-b-yitzhak» s w h b) :
    (r ↔ s) ↔ (a ↔ b) := by
  simp [test] at * <;> grind

end Talmud.TorahRewardComponents
