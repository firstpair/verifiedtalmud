import VerifiedTalmud.Catalog
/-! 35b:15–16. The first flag marks redemption with a coin, the second a coin bearing an image. “And bind up the money” requires a coin with an image, so for a coin redemption follows the image, and an unminted blank does not redeem. The first flag marks redemption with money, the second redemption on land. “And he shall give the money” requires money, so redeeming on land does not take effect. -/
namespace Talmud.RedeemedNotAsTheHalakhaRequires
open Catalog

def paragraph15 : List String := ["לעולם", "דנפדו", "ומאי", "לא", "נפדו", "שלא", "נפדו", "כהלכתן", "מעשר", "שני", "שפדאו", "על", "גב", "אסימון", "דרחמנא", "אמר", "(דברים", "יד,", "כה)", "וצרת", "הכסף", "דבר", "שיש", "לו", "צורה"]
def paragraph16 : List String := ["והקדש", "שחיללו", "על", "גבי", "קרקע", "דרחמנא", "אמר", "(ויקרא", "כז,", "יט)", "ונתן", "הכסף", "וקם", "לו"]

def words : List String := paragraph15 ++ paragraph16
abbrev redeemsTithe (coin hasImage : Bool) : Bool := coin && hasImage
abbrev redeemsConsecrated (money land : Bool) : Bool := money && !land

theorem textualCase (i : Bool) :
    ((words.drop 8).take 6 = ["מעשר", "שני", "שפדאו", "על", "גב", "אסימון"]) ∧
    (redeemsTithe true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (m : Bool) :
    ((words.drop 25).take 5 = ["והקדש", "שחיללו", "על", "גבי", "קרקע"]) ∧
    (redeemsConsecrated m true = false ∧ redeemsConsecrated true false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RedeemedNotAsTheHalakhaRequires
