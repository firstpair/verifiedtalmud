import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 27b:5-6. Rav Pappa’s festival exception for a scholar is reconciled by Rav Pappi with a eulogy away from the bier.
MODEL: For the intermediate days let physical presence or the day news arrives satisfy the presence condition. Count days from hearing, not death.
-/
namespace Talmud.EulogyNewsDay
open Catalog

def test (v w : Person) (s p : Prop) (d : Nat) := v=«rav-pappa» ∧ w=«rav-pappi» ∧ (s ∧ (p ∨ d=0))

def attribution6 : List String := ["והני", "מילי", "בפניו", "אבל", "שלא", "בפניו", "לא", "איני", "והא", "רב", "כהנא", "ספדיה", "לרב", "זביד", "מנהרדעא", "בפום", "נהרא", "אמר", "רב", "פפי", "יום", "שמועה", "הוה", "וכבפניו", "דמי"]

def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution6.drop 9).take 2 = ["רב", "כהנא"]) else
  if p = «rav-zevid-of-nehardea» then decide ((attribution6.drop 12).take 3 = ["לרב", "זביד", "מנהרדעא"]) else
  false

theorem criterion (s p : Prop) (d : Nat) :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rav-zevid-of-nehardea» = true) ∧
    ((test «rav-pappa» «rav-pappi» s p d ∧ ¬test «rav-pappa» «rav-pappi» s p (d+1)) ↔ s ∧ ¬p ∧ d=0) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-pappa»,«rav-pappi»] at * <;> grind

theorem boundary (s p : Prop) (d : Nat) (h : test «rav-pappa» «rav-pappi» s p d) :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rav-zevid-of-nehardea» = true) ∧
    ((test «rav-pappa» «rav-pappi» s p (d+1) ↔ p) ∧ (¬p → s ∧ d=0)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-pappa»,«rav-pappi»] at * <;> grind

end Talmud.EulogyNewsDay
