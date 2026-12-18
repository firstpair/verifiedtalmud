import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 165b:3-6. Rabbi Yirmeya inclines to combine one written and one oral testimony.
MODEL: Generalize as an arithmetic count of independent pairs for the same loan with no witness reused. Do not count claims or payments.
-/
namespace Talmud.MixedTestimony
open Catalog

def test (v : Person) (written oral pairs : Nat) := v=«rabbi-yirmeyah» ∧ pairs≤written ∧ pairs≤oral

def attribution5 : List String := ["אליבא", "דתנא", "קמא", "דרבי", "יהושע", "בן", "קרחה", "לא", "תיבעי", "לך", "דאפילו", "שנים", "בכתב", "ושנים", "על", "פה", "לא", "מצטרפי", "אלא", "כי", "תיבעי", "לך", "אליבא", "דר'", "יהושע", "בן", "קרחה", "שנים", "בכתב", "ושנים", "על", "פה", "הוא", "דמצטרפי", "אבל", "עד", "אחד", "בכתב", "ואחד", "על", "פה", "לא", "מצרפינן", "או", "דלמא", "לא", "שנא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((attribution5.drop 22).take 5 = ["אליבא", "דר'", "יהושע", "בן", "קרחה"]) else
  false

theorem ceiling (w o k : Nat) :
    (participant «rabbi-yehoshua-b-korha» = true) ∧
    ((test «rabbi-yirmeyah» w o k ∧ ¬test «rabbi-yirmeyah» w o (k+1)) ↔ k=min w o) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem gain (w o k : Nat) (h : test «rabbi-yirmeyah» w o k) (p : ¬test «rabbi-yirmeyah» w o (k+1)) :
    (participant «rabbi-yehoshua-b-korha» = true) ∧
    (test «rabbi-yirmeyah» (w+1) o (k+1) ↔ w<o) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.MixedTestimony
