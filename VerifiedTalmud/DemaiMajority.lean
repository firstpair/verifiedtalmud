import VerifiedTalmud.Catalog
import VerifiedTalmud.JointMeasures
/-! 2:1:1–5. Separate the issue of combined measures from the position of an individual household within the reported majority. The two groups partition a finite population. No inference about the household of the speaker. -/
namespace Talmud.DemaiMajority
open Catalog

def attribution : List String := ["שְׁמוּאֵל", "אַחֲוָה", "דְרַב", "בְּרֶכְיָה", "בְּשָׁעָה", "שֶׁגָּזְרוּ", "עַל", "הַדְּמַאי", "רוֹב", "הָעָם", "מַפְרִישִׁין", "אוֹתוֹ", "לְתוֹךְ", "בָּתֵּיהֶן."]

open JointMeasures
def acceptance (who : Person) (o a b : Nat) :=
  (who = «shimon-bar-yochai» ∧ separate o a b) ∨ (who = «rabbi-eliezer-b-hyrcanus» ∧ separate o a b)

theorem nonAggregation (o a b : Nat) :
    acceptance «shimon-bar-yochai» o a b ∧ ¬ 200*(a+b) ≤ o ↔ max a b ≤ o/200 ∧ o/200 < a+b := by
  simpa [acceptance, show «shimon-bar-yochai» ≠ «rabbi-eliezer-b-hyrcanus» by decide] using aggregation_gap o a b

def report (respondent source : Person) (total comply : Nat) :=
  respondent = «gamliel-the-twin» ∧ source = «samuel-the-brother-of-rav-berekhia» ∧ comply ≤ total ∧ total < 2*comply

theorem minimum (n m : Nat) :
    report «gamliel-the-twin» «samuel-the-brother-of-rav-berekhia» n m ↔ n / 2 + 1 ≤ m ∧ m ≤ n := by
  simp [report]
  omega

theorem roomForDissent (n : Nat) : (∃ m, report «gamliel-the-twin» «samuel-the-brother-of-rav-berekhia» n m ∧ m < n) ↔ 3 ≤ n := by
  simp only [minimum]
  constructor
  · rintro ⟨m,h,k⟩
    omega
  · intro h
    exact ⟨n-1, by omega⟩

theorem oneAbsent (n m : Nat) (even : n % 2 = 0) (h : report «gamliel-the-twin» «samuel-the-brother-of-rav-berekhia» n m) :
    report «gamliel-the-twin» «samuel-the-brother-of-rav-berekhia» (n-1) (m-1) := by
  rw [minimum] at *
  omega

end Talmud.DemaiMajority
