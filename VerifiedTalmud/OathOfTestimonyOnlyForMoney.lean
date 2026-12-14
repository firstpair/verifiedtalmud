import VerifiedTalmud.Catalog
/-! 33b:18–19. The flags mark a fit witness and a monetary claim. ר"ש in a mishna is taken as Rabbi Shimon bar Yoḥai. He compares “liable” here with “liable” in the deposit oath: both speak only of money claims. The flags mark the oath of deposit and a woman swearing. The deposit oath treats women like men, relatives like strangers and unfit like fit, unlike the oath of testimony. -/
namespace Talmud.OathOfTestimonyOnlyForMoney
open Catalog

def paragraph18 : List String := ["ר\"ש", "אומר", "חייב", "כאן", "וחייב", "בפקדון", "מה", "להלן", "אינו", "מדבר", "אלא", "בתביעת", "ממון", "אף", "כאן", "אינו", "מדבר", "אלא", "בתביעת", "ממון"]
def paragraph19 : List String := ["ועוד", "ק\"ו", "מה", "פקדון", "שעשה", "בו", "נשים", "כאנשים", "קרובים", "כרחוקים", "פסולים", "ככשרים", "וחייב", "על"]

def words : List String := paragraph18 ++ paragraph19
abbrev testimonyOath (fitWitness moneyClaim : Bool) : Bool := fitWitness && moneyClaim
abbrev oathCovers (depositOath woman : Bool) : Bool := depositOath || !woman

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["ר\"ש", "אומר", "חייב"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 5 = ["אינו", "מדבר", "אלא", "בתביעת", "ממון"]) ∧
    (testimonyOath true true = true ∧ testimonyOath w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 4 = ["שעשה", "בו", "נשים", "כאנשים"]) ∧
    (oathCovers true w = true ∧ oathCovers false true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OathOfTestimonyOnlyForMoney
