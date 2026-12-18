import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PairedSharpening
open Catalog
set_option autoImplicit false

def credit (p : Person) (a b : Prop) (n : Nat) := p=«rabbi-ammi» ∧ ((a ∧ b ∧ n=3) ∨ (¬(a ∧ b) ∧ n=2))

def attribution20 : List String := ["אמר", "רבי", "אמי", "שנים", "ושבת", "מצטרפין", "אמר", "ליה", "רב", "נחמן", "ושבת", "גברא", "הוא", "אלא", "אמר", "רבי", "אמי", "שני", "תלמידי", "חכמים", "המחדדין", "זה", "את", "זה", "בהלכה", "מצטרפין", "מחוי", "רב", "חסדא", "כגון", "אנא", "ורב", "ששת", "מחוי", "רב", "ששת", "כגון", "אנא", "ורב", "חסדא"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution20.drop 8).take 2 = ["רב", "נחמן"]) else
  if p = «rav-chisda» then decide ((attribution20.drop 26).take 3 = ["מחוי", "רב", "חסדא"]) else
  if p = «rav-sheshet» then decide ((attribution20.drop 33).take 3 = ["מחוי", "רב", "ששת"]) else
  false

theorem reciprocal (a b : Prop) (n : Nat) (x : credit «rabbi-ammi» a b n) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «rav-chisda» = true ∧
     participant «rav-sheshet» = true) ∧
    (credit «rabbi-ammi» b a n ∧ (3≤n ↔ a ∧ b)) := by
  refine ⟨by decide, ?_⟩
  unfold credit at *
  grind

theorem oneWay (a : Prop) (n : Nat) (x : credit «rabbi-ammi» a False n) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «rav-chisda» = true ∧
     participant «rav-sheshet» = true) ∧
    (n<3 ∧ (credit «rabbi-ammi» a True 3 ↔ a)) := by
  refine ⟨by decide, ?_⟩
  unfold credit at *
  grind

end Talmud.PairedSharpening
