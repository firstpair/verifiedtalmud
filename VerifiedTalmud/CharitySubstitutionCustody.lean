import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 6a:15-16. Rav Nahman transmits Rav’s broad permission to replace a designated charity coin and the baraita marks receipt as a cutoff.
MODEL: Apply the baraita to the stated coin formulation. Track declaration, substitution and collection in chronological units. The loan must be capable of replacement and the deadline for giving is held fixed.
-/
namespace Talmud.CharitySubstitutionCustody
open Catalog

def test (v w : Person) (d s c : Nat) := v=«rav-nachman-b-yaakov» ∧ w=«rav» ∧ (d≤s ∧ s<c)

def attribution15 : List String := ["אמר", "רב", "כהנא", "אמריתא", "לשמעתא", "קמיה", "דרב", "זביד", "מנהרדעא", "אמר", "אתון", "הכי", "מתניתו", "לה", "אנן", "הכי", "מתנינן", "לה", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "האומר", "סלע", "זו", "לצדקה", "מותר", "לשנותה", "בין", "לעצמו", "בין", "לאחר", "בין", "אמר", "עלי", "בין", "אמר", "הרי", "זו:"]

def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution15.drop 1).take 2 = ["רב", "כהנא"]) else
  if p = «rav-zevid-of-nehardea» then decide ((attribution15.drop 6).take 3 = ["דרב", "זביד", "מנהרדעא"]) else
  if p = «rabbah-b-avuha» then decide ((attribution15.drop 22).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem criterion (d s c x : Nat) (h : test «rav-nachman-b-yaakov» «rav» d s c) :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rav-zevid-of-nehardea» = true ∧
     participant «rabbah-b-avuha» = true) ∧
    (test «rav-nachman-b-yaakov» «rav» d (s+x) c ↔ x<c-s) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-nachman-b-yaakov»,«rav»] at * <;> grind

theorem boundary (d s c t : Nat) (h : test «rav-nachman-b-yaakov» «rav» d s c) :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rav-zevid-of-nehardea» = true ∧
     participant «rabbah-b-avuha» = true) ∧
    (test «rav-nachman-b-yaakov» «rav» d s t ∧ ¬test «rav-nachman-b-yaakov» «rav» d t c ↔ c≤t) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-nachman-b-yaakov»,«rav»] at * <;> grind

end Talmud.CharitySubstitutionCustody
