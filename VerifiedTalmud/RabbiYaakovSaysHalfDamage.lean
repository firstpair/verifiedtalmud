import VerifiedTalmud.Catalog
/-! 39b:8–9. The number is the full damage. In the baraita Rabbi Ya’akov rules half the damage, as for an innocuous ox, even though the owner is not competent. Plain Rabbi Ya’akov of a baraita is taken to be the catalog’s Rabbi Ya’akov (rabbi-yaakov-b-qorshai). The flags mark owning the ox and causing the harm. Rabbi Ya’akov neither owns the ox nor caused the damage, so he cannot be the payer; the baraita must report his ruling that the owner’s side pays. -/
namespace Talmud.RabbiYaakovSaysHalfDamage
open Catalog

def paragraph8 : List String := ["ת\"ר", "שור", "חרש", "שוטה", "וקטן", "שנגח", "רבי", "יעקב", "משלם", "ח\"נ"]
def paragraph9 : List String := ["ר'", "יעקב", "מאי", "עבידתיה", "אלא", "אימא", "רבי", "יעקב", "אומר", "משלם", "ח\"נ"]

def words : List String := paragraph8 ++ paragraph9
abbrev halfDamage (damage : Nat) : Nat := damage / 2
abbrev mustPay (ownsOx causedHarm : Bool) : Bool := ownsOx || causedHarm

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 6).take 2 = ["רבי", "יעקב"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 1).take 5 = ["שור", "חרש", "שוטה", "וקטן", "שנגח"]) ∧
    (halfDamage 100 = 50 ∧ halfDamage (2 * d) = d) := by
  refine ⟨by decide, ?_⟩
  unfold halfDamage
  omega

theorem consequence (h : Bool) :
    (inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 14).take 6 = ["אלא", "אימא", "רבי", "יעקב", "אומר", "משלם"]) ∧
    (mustPay false false = false ∧ mustPay true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RabbiYaakovSaysHalfDamage
