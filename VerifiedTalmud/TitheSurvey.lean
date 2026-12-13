import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 9:11:1-3. Yoḥanan reports the High Priest’s finding of varying practice for first and second tithes.
MODEL: Apply the mixed-practice description separately to each tithe. Classify respondents by whether they separated each. The text gives no sample size or correlation.
-/
namespace Talmud.TitheSurvey
open Catalog

def mixed (who : Person) (both first second neither : Nat) :=
  who=«yochanan-the-high-priest» ∧ 0<both+first ∧ 0<both+second ∧ 0<second+neither ∧ 0<first+neither

theorem minimum (b f s n : Nat) (h : mixed «yochanan-the-high-priest» b f s n) :
    2≤b+f+s+n ∧ (b+f+s+n=2 → b=n ∧ f=s) := by
  unfold mixed at h; omega

theorem correlation (k : Nat) (h : k>0) :
    mixed «yochanan-the-high-priest» k 0 0 k ∧ mixed «yochanan-the-high-priest» 0 k k 0 := by
  simp [mixed,h]

end Talmud.TitheSurvey
