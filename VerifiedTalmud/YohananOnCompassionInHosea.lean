import VerifiedTalmud.Catalog
/-! 87b:15. The affirmative promise of compassion is followed by the designation of one previously denied compassion. Model the earlier designation and the new promise as distinct stages. The cited reversal requires a change from absence to presence. -/
namespace Talmud.YohananOnCompassionInHosea
open Catalog

def words : List String := ["ור'", "יוחנן", "אמר", "מהכא", "(הושע", "ב,", "כה)", "ורחמתי", "את", "לא", "רוחמה"]

abbrev cited148 := words.drop 7
abbrev compassion148 (prior promised : Bool) := !prior && promised

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ור'", "יוחנן"]) else
  if p = «hoshea-(the-prophet)» then decide ((words.drop 4).take 1 = ["(הושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «hoshea-(the-prophet)» = true ∧
     (words.drop 0).take 4 = ["ור'", "יוחנן", "אמר", "מהכא"] ∧
     (words.drop 7).take 4 = ["ורחמתי", "את", "לא", "רוחמה"]) ∧
    (cited148.take 2 = ["ורחמתי","את"] ∧ cited148.drop 2 = ["לא","רוחמה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p q : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «hoshea-(the-prophet)» = true ∧
     (words.drop 7).take 4 = ["ורחמתי", "את", "לא", "רוחמה"]) ∧
    (compassion148 p q = true ↔ p = false ∧ q = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> decide

end Talmud.YohananOnCompassionInHosea
