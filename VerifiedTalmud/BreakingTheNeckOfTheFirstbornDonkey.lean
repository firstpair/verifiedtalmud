import VerifiedTalmud.Catalog
/-! 9b:18–20. The first flag marks Rabbi Shimon’s view that benefit from an unredeemed firstborn donkey is permitted, the second that its neck has been broken. Rabba says Rabbi Shimon concedes that after the neck is broken it is forbidden. Rabbi Shimon of this baraita dispute is the Tanna Shimon bar Yoḥai; plain Rabba is taken to be Rabba bar Naḥmani. The first flag marks that the heifer whose neck is broken is forbidden, the second that the verbal analogy “breaking the neck” applies. The donkey takes the heifer’s prohibition through the analogy. -/
namespace Talmud.BreakingTheNeckOfTheFirstbornDonkey
open Catalog

def paragraph18 : List String := ["בשלמא", "לר'", "יהודה", "היינו", "דכתיב", "צאנך", "ושורך", "אטו", "צאנך", "אלא", "לרבי", "שמעון", "שורך", "וצאנך", "למה", "לי", "קשיא"]
def paragraph19 : List String := ["אמר", "רבה", "ומודה", "ר'", "שמעון", "לאחר", "עריפה", "שהוא", "אסור"]
def paragraph20 : List String := ["מאי", "טעמא", "גמר", "עריפה", "עריפה", "מעגלה", "ערופה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev benefitPermitted (shimonView neckBroken : Bool) : Bool := shimonView && !neckBroken
abbrev forbiddenLike (heiferForbidden analogy : Bool) : Bool := heiferForbidden && analogy

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 17).take 2 = ["אמר", "רבה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 2 = ["לרבי", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 4 = ["לאחר", "עריפה", "שהוא", "אסור"]) ∧
    (benefitPermitted s true = false ∧ benefitPermitted true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 28).take 5 = ["גמר", "עריפה", "עריפה", "מעגלה", "ערופה"]) ∧
    (forbiddenLike true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BreakingTheNeckOfTheFirstbornDonkey
