import VerifiedTalmud.Catalog
/-! 33b:10. The edition explains that redemption can be required even when consecration does not take effect. The second flag marks the rabbinic safeguard. It prevents the impression that consecrated property can leave without redemption. In the lien case the requirement depends on this decree. -/
namespace Talmud.RedemptionDespiteTheLien
open Catalog

def words : List String := ["הקדישו", "מוקדש", "אפילו", "לר\"ע", "משום", "דר'", "אבהו", "דא\"ר", "אבהו", "גזירה", "שמא", "יאמרו", "הקדש", "יוצא", "בלא", "פדיון:"]

abbrev mustRedeem (effective safeguard : Bool) := effective || safeguard

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 1 = ["לר\"ע"]) else
  if p = «rabbi-abahu» then decide ((words.drop 6).take 1 = ["אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 4 = ["הקדישו", "מוקדש", "אפילו", "לר\"ע"]) ∧
    (mustRedeem false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 9).take 7 = ["גזירה", "שמא", "יאמרו", "הקדש", "יוצא", "בלא", "פדיון:"]) ∧
    (mustRedeem false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RedemptionDespiteTheLien
