import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 45b:7. Two reports of Rav Gazza name different authorities and disagree on the married case.
MODEL: Treat these as rival attributions. Link the first to Yose bar Avin and the second to Yose bar Zevida conditionally, without adjudicating.
-/
namespace Talmud.CompetingGazzaReports
open Catalog

def test (v : Person) (married : Prop) := v=«rabbi-yose-b-zevida» ∨ ¬married

def attribution7 : List String := ["אמר", "רבינא", "אמר", "לי", "רב", "גזא", "איקלע", "ר'", "יוסי", "בר", "אבין", "לאתרין", "והוה", "עובדא", "בפנויה", "ואכשר", "באשת", "איש", "ופסיל", "א\"ר", "ששת", "לדידי", "אמר", "לי", "רב", "גזא", "לא", "ר'", "יוסי", "בר", "אבין", "הוה", "אלא", "רבי", "יוסי", "ברבי", "זבידא", "הוה", "ואכשר", "בין", "בפנויה", "בין", "באשת", "איש", "א\"ל", "רב", "אחא", "בריה", "דרבה", "לרבינא", "איקלע", "אמימר", "לאתרין", "ואכשר", "בין", "בפנויה", "בין", "באשת", "איש"]

def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((attribution7.drop 0).take 2 = ["אמר", "רבינא"]) else
  if p = «rav-gaza» then decide ((attribution7.drop 2).take 5 = ["אמר", "לי", "רב", "גזא", "איקלע"]) else
  if p = «rav-sheshet» then decide ((attribution7.drop 19).take 2 = ["א\"ר", "ששת"]) else
  if p = «rav-aha-son-of-rabba» then decide ((attribution7.drop 45).take 4 = ["רב", "אחא", "בריה", "דרבה"]) else
  if p = «amemar» then decide ((attribution7.drop 51).take 1 = ["אמימר"]) else
  false

theorem diagnose (m : Prop) :
    (participant «ravina-unspecified» = true ∧
     participant «rav-gaza» = true ∧
     participant «rav-sheshet» = true ∧
     participant «rav-aha-son-of-rabba» = true ∧
     participant «amemar» = true) ∧
    ((test «rabbi-yose-b-zevida» m ∧ ¬test «rebbi-yose-b-rebbu-abun» m) ↔ m) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rebbi-yose-b-rebbu-abun»,«rabbi-yose-b-zevida»] at * <;> grind

theorem robust (m n : Prop) :
    (participant «ravina-unspecified» = true ∧
     participant «rav-gaza» = true ∧
     participant «rav-sheshet» = true ∧
     participant «rav-aha-son-of-rabba» = true ∧
     participant «amemar» = true) ∧
    (((test «rebbi-yose-b-rebbu-abun» m ∧ test «rebbi-yose-b-rebbu-abun» n) ↔ (test «rabbi-yose-b-zevida» m ∧ test «rabbi-yose-b-zevida» n)) ↔ ¬m ∧ ¬n) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rebbi-yose-b-rebbu-abun»,«rabbi-yose-b-zevida»] at * <;> grind

end Talmud.CompetingGazzaReports
