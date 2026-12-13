import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 6:7:4. The discussion following Abba bar Zamina’s report in Hoshaia’s name dates the episode involving Rizpah from Nisan 16 to Marḥeshvan 17.
MODEL: Count elapsed days, assuming seven intervening month lengths of 29 or 30 days. Do not assume a fixed calendar or attribute the anonymous calculation to the reporter.
-/
namespace Talmud.RizpahDates
open Catalog

def span (subject : Person) (long days : Nat) :=
  subject=«rizpah-the-daughter-of-aiyah» ∧ long≤7 ∧ days+16=30*long+29*(7-long)+17

theorem bounds (d : Nat) :
    (∃ n, span «rizpah-the-daughter-of-aiyah» n d) ↔ 204≤d ∧ d≤211 := by
  constructor
  · rintro ⟨n,h⟩; unfold span at h; omega
  · intro h; exact ⟨d-204,rfl,by omega,by omega⟩

theorem wholeWeeks (n d : Nat) (h : span «rizpah-the-daughter-of-aiyah» n d) :
    d%7=0 ↔ n=6 ∧ d=210 := by
  unfold span at h; omega

end Talmud.RizpahDates
