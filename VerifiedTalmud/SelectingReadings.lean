import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 74a:3-4. Rav Ḥisda, Rav Yosef and Abaye propose different readings of permission to select. Rava approves Abaye’s reading.
MODEL: Compare the proposed permission criteria separately. Failure of permission alone does not settle liability.
-/
namespace Talmud.SelectingReadings
open Catalog

def permit (v : Person) (small hand immediate : Prop) :=
  if v=«rav-chisda» then small else if v=«rav-yosef-b-chiyya» then hand else immediate

theorem consensus (a b c : Prop) :
    (permit «rav-chisda» a b c ∧ permit «rav-yosef-b-chiyya» a b c ∧ permit «abaye» a b c) ↔ a ∧ b ∧ c := by
  simp [permit,«rav-chisda»,«rav-yosef-b-chiyya»,«abaye»]

theorem split (p : Prop) :
    ∃ a b c : Prop, (permit «rav-chisda» a b c ↔ p) ∧ (permit «rav-yosef-b-chiyya» a b c ↔ p) ∧ (permit «abaye» a b c ↔ ¬p) := by
  exact ⟨p,p,¬p,by simp [permit,«rav-chisda»,«rav-yosef-b-chiyya»,«abaye»]⟩

end Talmud.SelectingReadings
