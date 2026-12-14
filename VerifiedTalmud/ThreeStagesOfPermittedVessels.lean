import VerifiedTalmud.Catalog
/-! 123b:9–10. The number counts the stages of permission before all vessels were allowed: three, as the baraita says “they permitted” three times. The flags say the vessel serves a forbidden use, that it is moved for its place, and that it needs two hands. At the third stage a forbidden-use vessel moved for its place, or any vessel needing two hands, was still excluded. -/
namespace Talmud.ThreeStagesOfPermittedVessels
open Catalog

def paragraph9 : List String := ["מאי", "התירו", "וחזרו", "והתירו", "וחזרו", "והתירו"]
def paragraph10 : List String := ["אמר", "אביי", "התירו", "דבר", "שמלאכתו", "להיתר", "לצורך", "גופו", "וחזרו", "והתירו", "דבר", "שמלאכתו", "להיתר", "לצורך", "מקומו", "וחזרו", "והתירו", "דבר", "שמלאכתו", "לאיסור", "לצורך", "גופו", "אין", "לצורך", "מקומו", "לא", "ועדיין", "בידו", "אחת", "אין", "בשתי", "ידיו", "לא", "עד", "שאמרו", "כל", "הכלים", "ניטלין", "בשבת", "ואפי'", "בשתי", "ידים"]

def words : List String := paragraph9 ++ paragraph10
abbrev permissionsBeforeAll : Nat := 3
abbrev movableAtThirdStage (forbiddenUse forItsPlace twoHands : Bool) : Bool := !(forbiddenUse && forItsPlace) && !twoHands

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 3 = ["אמר", "אביי", "התירו"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 6 = ["מאי", "התירו", "וחזרו", "והתירו", "וחזרו", "והתירו"]) ∧
    (k < permissionsBeforeAll ↔ k ≤ 2) := by
  refine ⟨by decide, ?_⟩
  unfold permissionsBeforeAll
  omega

theorem consequence (f p h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 23).take 16 = ["דבר", "שמלאכתו", "לאיסור", "לצורך", "גופו", "אין", "לצורך", "מקומו", "לא", "ועדיין", "בידו", "אחת", "אין", "בשתי", "ידיו", "לא"]) ∧
    (movableAtThirdStage true true h = false ∧ movableAtThirdStage f p true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> cases h <;> decide

end Talmud.ThreeStagesOfPermittedVessels
