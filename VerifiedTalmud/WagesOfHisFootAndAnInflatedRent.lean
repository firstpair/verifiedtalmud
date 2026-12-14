import VerifiedTalmud.Catalog
/-! 5:1:8. Explanations: 1 Rebbi La (rabbi-ila-jerusalem, whose aliases include רבי לא), the case where he pays him the wage of his walking; 2 Rebbi Zeïra (rav-zera), he becomes like one who rents him the dwelling at a high price. The first flag marks Rebbi La’s case of a walking wage, the second Rebbi Zeïra’s inflated rent. Either explanation accounts for it. -/
namespace Talmud.WagesOfHisFootAndAnInflatedRent
open Catalog

def words : List String := ["רִבִּי", "לָא", "אָמַר", "בְּנוֹתֵן", "לוֹ", "שְׂכַר", "רַגְלוֹ.", "רִבִּי", "זֵירָא", "אָמַר.", "נַעֲשֶׂה", "כְּמַשְׂכִּיר", "לוֹ", "דִּירָה", "בְיוֹקֶר."]

abbrev explanation (p : Person) : Nat := if p = «rabbi-ila-jerusalem» then 1 else if p = «rav-zera» then 2 else 0
abbrev explained (walkingWage inflatedRent : Bool) : Bool := walkingWage || inflatedRent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 0).take 3 = ["רִבִּי", "לָא", "אָמַר"]) else
  if p = «rav-zera» then decide ((words.drop 7).take 3 = ["רִבִּי", "זֵירָא", "אָמַר."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 3).take 4 = ["בְּנוֹתֵן", "לוֹ", "שְׂכַר", "רַגְלוֹ."]) ∧
    (explanation «rabbi-ila-jerusalem» = 1 ∧ explanation «rav-zera» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w r : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 10).take 5 = ["נַעֲשֶׂה", "כְּמַשְׂכִּיר", "לוֹ", "דִּירָה", "בְיוֹקֶר."]) ∧
    (explained w r = true ↔ (w = true ∨ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

end Talmud.WagesOfHisFootAndAnInflatedRent
