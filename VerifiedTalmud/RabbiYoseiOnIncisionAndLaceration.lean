import VerifiedTalmud.Catalog
/-! 21a:1. The flags say he made an incision and a laceration. For Rabbi Yosei, taken as the Tanna rabbi-yose-b-chalafta (assumed), they are one transgression. The first flag says “for the dead” is written there, the second that the act is for the dead. The prohibition applies only to what is done for the dead. -/
namespace Talmud.RabbiYoseiOnIncisionAndLaceration
open Catalog

def words : List String := ["קסבר", "רבי", "יוסי", "שריטה", "וגדידה", "אחת", "היא", "וכתיב", "התם", "למת"]

abbrev lashes (incision laceration : Bool) : Nat := if incision || laceration then 1 else 0
abbrev forTheDead (written dead : Bool) : Bool := written && dead

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 4 = ["שריטה", "וגדידה", "אחת", "היא"]) ∧
    (lashes true true = 1 ∧ lashes false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 3 = ["וכתיב", "התם", "למת"]) ∧
    (forTheDead true d = d ∧ forTheDead false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RabbiYoseiOnIncisionAndLaceration
