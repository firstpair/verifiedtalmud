import VerifiedTalmud.Catalog
/-! 65b:1. The flag says whether the payment equals the principal. Where double payment applies, neither the fifth nor the guilt offering. -/
namespace Talmud.NoFifthWhereDoublePayment
open Catalog

def words : List String := ["וחכמים", "אומרים", "(ויקרא", "ה,", "כד)", "בראשו", "וחמישיתו", "ממון", "המשתלם", "בראש", "מוסיף", "חומש", "ממון", "שאין", "משתלם", "בראש", "אין", "מוסיף", "חומש", "ר\"ש", "בן", "יוחאי", "אומר", "אין", "חומש", "ואשם", "משתלם", "במקום", "שיש", "כפל"]

abbrev fifth2402 (paidByPrincipal : Bool) : Bool := paidByPrincipal

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 19).take 4 = ["ר\"ש", "בן", "יוחאי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 12 = ["ממון", "המשתלם", "בראש", "מוסיף", "חומש", "ממון", "שאין", "משתלם", "בראש", "אין", "מוסיף", "חומש"]) ∧
    (fifth2402 true = true ∧ fifth2402 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 7 = ["אין", "חומש", "ואשם", "משתלם", "במקום", "שיש", "כפל"]) ∧
    (fifth2402 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoFifthWhereDoublePayment
