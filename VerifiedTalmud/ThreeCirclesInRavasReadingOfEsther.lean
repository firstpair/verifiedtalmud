import VerifiedTalmud.Catalog
/-! 13b:14. Represent the narrative by three nested groups. Treat Mordecai as one of the Sages. Others denotes the remaining Jews in the narrative. These stages describe the expansion of Haman’s intent. -/
namespace Talmud.ThreeCirclesInRavasReadingOfEsther
open Catalog

def words : List String := ["ויבז", "בעיניו", "לשלוח", "יד", "במרדכי", "לבדו", "אמר", "רבא", "בתחילה", "במרדכי", "לבדו", "ולבסוף", "בעם", "מרדכי", "ומנו", "רבנן", "ולבסוף", "בכל", "היהודים"]

inductive Group where | mordecai | otherSages | others deriving DecidableEq
abbrev included (stage : Nat) : Group → Prop | .mordecai => True | .otherSages => 2 ≤ stage | .others => 3 ≤ stage

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 2 = ["אמר", "רבא"]) else
  if p = «mordekhai» then decide ((words.drop 4).take 1 = ["במרדכי"]) else
  false

theorem textualCase (g : Group) :
    (inPassage «rava» = true ∧
     inPassage «mordekhai» = true ∧
     (words.drop 8).take 3 = ["בתחילה", "במרדכי", "לבדו"] ∧
     (words.drop 11).take 5 = ["ולבסוף", "בעם", "מרדכי", "ומנו", "רבנן"]) ∧
    ((included 2 g ∧ ¬ included 1 g) ↔ g = .otherSages) := by
  refine ⟨by decide, ?_⟩
  cases g <;> simp [included]

theorem consequence (g : Group) :
    (inPassage «rava» = true ∧
     inPassage «mordekhai» = true ∧
     (words.drop 16).take 3 = ["ולבסוף", "בכל", "היהודים"]) ∧
    (included 3 g ∧ (¬ included 2 g ↔ g = .others)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> simp [included]

end Talmud.ThreeCirclesInRavasReadingOfEsther
