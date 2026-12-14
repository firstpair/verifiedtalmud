import VerifiedTalmud.Catalog
/-! 8a:8. Each man sits in one cubit, so the men occupy as many cubits as there are men. The speaker is called Rav Asi, a name shared by several Sages, and is not modeled. He does not count the space the men occupy, so his figure is the inner circle formed by the seated men. -/
namespace Talmud.MenSittingInACircle
open Catalog

def words : List String := ["אמר", "ליה", "רב", "אסי", "לרב", "אשי", "לעולם", "גברא", "באמתא", "יתיב", "ורבי", "יוחנן", "מקום", "גברי", "לא", "קחשיב"]

abbrev cubitsForMen (men perMan : Nat) : Nat := men * perMan
abbrev measuredCircle (countsMenSpace : Bool) (outer inner : Nat) : Nat := cond countsMenSpace outer inner

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 4).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 3 = ["ורבי", "יוחנן", "מקום"]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 4 = ["לעולם", "גברא", "באמתא", "יתיב"]) ∧
    (cubitsForMen m 1 = m) := by
  refine ⟨by decide, ?_⟩
  unfold cubitsForMen
  omega

theorem consequence (o i : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 6 = ["ורבי", "יוחנן", "מקום", "גברי", "לא", "קחשיב"]) ∧
    (measuredCircle false o i = i) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.MenSittingInACircle
