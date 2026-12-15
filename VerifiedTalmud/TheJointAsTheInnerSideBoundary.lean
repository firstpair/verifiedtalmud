import VerifiedTalmud.Catalog
/-! 58a:10. Model positions along the inner side increasing toward the joint. Treat until as inclusive for the boundary itself. Retain the inside requirement separately from the extent supplied by Yannai’s school. Compare only the stated location test. -/
namespace Talmud.TheJointAsTheInnerSideBoundary
open Catalog

def words : List String := ["על", "שוקה", "ועל", "פרסותיה", "מבפנים", "וכו'", "מבפנים", "עד", "היכא", "אמרי", "דבי", "רבי", "ינאי", "עד", "מקום", "חבק"]

abbrev within (inner : Bool) (position joint : Nat) := inner = true ∧ position ≤ joint

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 11).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase (j k : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 6).take 3 = ["מבפנים", "עד", "היכא"] ∧
     (words.drop 13).take 3 = ["עד", "מקום", "חבק"]) ∧
    (within true j j ∧ ¬ within true (j+k+1) j) := by
  refine ⟨by decide, ?_⟩
  simp [within] <;> omega

theorem consequence (p j : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 5 = ["על", "שוקה", "ועל", "פרסותיה", "מבפנים"] ∧
     (words.drop 9).take 7 = ["אמרי", "דבי", "רבי", "ינאי", "עד", "מקום", "חבק"]) ∧
    (p ≤ j → within true p j ∧ ¬ within false p j) := by
  refine ⟨by decide, ?_⟩
  simp [within]

end Talmud.TheJointAsTheInnerSideBoundary
