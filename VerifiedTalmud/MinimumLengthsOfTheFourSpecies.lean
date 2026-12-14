import VerifiedTalmud.Catalog
/-! 32b:7. The inputs are the lengths of lulav and myrtle in handbreadths. The myrtle needs three, the lulav four. He measures the handbreadths by a cubit divided into five. Taking a cubit as 240 tenths of a finger, his handbreadth is 48 against the usual 40, so the same count of handbreadths is longer. -/
namespace Talmud.MinimumLengthsOfTheFourSpecies
open Catalog

def words : List String := ["גופא", "שיעור", "הדס", "וערבה", "שלשה", "ולולב", "ארבעה", "ר'", "טרפון", "אומר", "באמה", "בת", "חמשה", "טפחים"]

abbrev valid (lulav myrtle : Nat) : Bool := decide (myrtle ≥ 3 ∧ lulav ≥ myrtle + 1)
abbrev handbreadth (cubit parts : Nat) : Nat := cubit / parts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 7).take 2 = ["ר'", "טרפון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 1).take 6 = ["שיעור", "הדס", "וערבה", "שלשה", "ולולב", "ארבעה"]) ∧
    (valid 4 3 = true ∧ valid 3 3 = false ∧ valid 4 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 7).take 7 = ["ר'", "טרפון", "אומר", "באמה", "בת", "חמשה", "טפחים"]) ∧
    (handbreadth 240 5 = 48 ∧ handbreadth 240 6 = 40) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinimumLengthsOfTheFourSpecies
