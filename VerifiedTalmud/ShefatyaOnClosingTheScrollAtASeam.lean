import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 32a:7. Read the two reporting verbs in order, with Shefatya transmitting Rabbi Yohanan’s ruling. Represent seams by positions along the scroll and test membership of the closing position. -/
namespace Talmud.ShefatyaOnClosingTheScrollAtASeam
open Catalog

def words : List String := ["אמר", "ר'", "שפטיה", "אמר", "ר'", "יוחנן", "הגולל", "ספר", "תורה", "צריך", "שיעמידנו", "על", "התפר"]

abbrev aligned60 (seams : List Nat) (closing : Nat) := closing ∈ seams
abbrev chain60 := («rabbi-shefatya»,«rabbi-yochanan-b-napacha»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shefatya» then decide ((words.drop 2).take 1 = ["שפטיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shefatya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["אמר", "ר'", "שפטיה", "אמר", "ר'", "יוחנן"]) ∧
    (chain60.1 ≠ chain60.2 ∧ words.idxOf "שפטיה" < words.idxOf "יוחנן") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (seams : List Nat) (n : Nat) :
    (inPassage «rabbi-shefatya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 7 = ["הגולל", "ספר", "תורה", "צריך", "שיעמידנו", "על", "התפר"]) ∧
    (aligned60 seams.reverse n ↔ aligned60 seams n) := by
  refine ⟨by decide, ?_⟩
  simp [aligned60]

end Talmud.ShefatyaOnClosingTheScrollAtASeam
