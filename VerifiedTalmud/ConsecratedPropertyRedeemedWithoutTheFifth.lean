import VerifiedTalmud.Catalog
/-! 54a:11. The first flag marks consecrated property, the second that the added fifth was paid. Consecrated property paid without the fifth is redeemed. The first flag marks that the Temple treasurers demand payment, the second consecrated property. Because the treasurers collect the fifth from him in the market, it does not hold up the redemption. -/
namespace Talmud.ConsecratedPropertyRedeemedWithoutTheFifth
open Catalog

def words : List String := ["אמר", "ר'", "יוחנן", "הכל", "מודים", "בהקדש", "שחילל", "הואיל", "וגזברין", "תובעין", "אותו", "בשוק"]

abbrev redeemed (consecrated fifthPaid : Bool) : Bool := consecrated || fifthPaid
abbrev treasurersCollect (demand consecrated : Bool) : Bool := demand && consecrated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["הכל", "מודים", "בהקדש", "שחילל"]) ∧
    (redeemed true f = true ∧ redeemed false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 5 = ["הואיל", "וגזברין", "תובעין", "אותו", "בשוק"]) ∧
    (treasurersCollect t true = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ConsecratedPropertyRedeemedWithoutTheFifth
