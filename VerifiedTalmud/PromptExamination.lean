import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 60b:12-13. Rav’s timing condition governs whether two other women can rely on a positive examination.
MODEL: Hold the positive finding fixed and exclude independent grounds for attribution. Use the last qualifying tick as cutoff.
-/
namespace Talmud.PromptExamination
open Catalog

def test (v : Person) (delay limit : Nat) := v=«rav» ∧ delay≤limit

def attribution13 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "רב", "והוא", "שבדקה", "עצמה", "בשיעור", "וסת"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution13.drop 2).take 2 = ["רב", "יהודה"]) else
  false

theorem window (a b c : Nat) (h : test «rav» a c) :
    (participant «rav-yehudah-b-yechezkel» = true) ∧
    (¬test «rav» (a+b) c ↔ c-a<b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem common (a b c : Nat) :
    (participant «rav-yehudah-b-yechezkel» = true) ∧
    (test «rav» (max a b) c ↔ test «rav» a c ∧ test «rav» b c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.PromptExamination
