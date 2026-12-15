import VerifiedTalmud.Catalog
/-! 5a:12. Use the aligned explanation’s four handbreadths and add the two perpendicular portions. Place one opening at each end. Each uses two units along the shared side and two on its own return. -/
namespace Talmud.YosefCornerApertures
open Catalog

def words : List String := ["ורב", "יוסף", "דפתח", "ליה", "בקרן", "זוית"]

abbrev fits (along across : Nat) := along + across ≥ 4

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 2 = ["ורב", "יוסף"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 6 = ["ורב", "יוסף", "דפתח", "ליה", "בקרן", "זוית"]) ∧
    (fits a b ↔ 4 - a ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold fits
  omega

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 2).take 4 = ["דפתח", "ליה", "בקרן", "זוית"]) ∧
    (∃ a b : Nat, a + b = 4 ∧ fits a 2 ∧ fits b 2 ∧ ¬ fits a 0 ∧ ¬ fits b 0) := by
  refine ⟨by decide, ?_⟩
  exact ⟨2,2,by decide⟩

end Talmud.YosefCornerApertures
