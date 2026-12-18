import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 70a:2. Rav Anan reports a broad permission for orphan funds and Rav Nahman asks for the actual facts.
MODEL: Test whether a favorable incident supports an exception to the ordinary bar if it was already outside that bar. Neither the facts nor a final ruling are supplied on this side.
-/
namespace Talmud.OrphanFundsInference
open Catalog

def test (v w : Person) (p b e : Prop) := v=«rav-anan» ∧ w=«rav-nachman-b-yaakov» ∧ ((p → ¬b ∨ e))

def attribution2 : List String := ["אמר", "רב", "ענן", "אמר", "שמואל", "מעות", "של", "יתומים", "מותר", "להלוותן", "ברבית", "אמר", "ליה", "רב", "נחמן", "משום", "דיתמי", "נינהו", "ספינא", "להו", "איסורא", "יתמי", "דאכלי", "דלאו", "דידהו", "ליזלו", "בתר", "שבקייהו", "אמר", "ליה", "אימא", "לי", "איזו", "גופא", "דעובדא", "היכי", "הוה"]

def participant (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((attribution2.drop 4).take 1 = ["שמואל"]) else
  false

theorem criterion (p b : Prop) :
    (participant «shmuel-(amora)» = true) ∧
    (test «rav-anan» «rav-nachman-b-yaakov» p b True ∧ ¬test «rav-anan» «rav-nachman-b-yaakov» p b False ↔ p ∧ b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-anan»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (b e : Prop) (q : test «rav-anan» «rav-nachman-b-yaakov» True b e) :
    (participant «shmuel-(amora)» = true) ∧
    (test «rav-anan» «rav-nachman-b-yaakov» True b (¬e) ↔ ¬b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-anan»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.OrphanFundsInference
