import VerifiedTalmud.Catalog
/-! 27b:13. The first flag marks joining by a fraction of the animal, the second joining for a sum of money. Naming a sum resembles trade on the Festival and is not allowed. He may say a half, a third or a quarter, a fraction without a price. -/
namespace Talmud.PartnersByFractionNotBySela
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "לא", "יאמר", "אדם", "לחברו", "הריני", "עמך", "בסלע", "הריני", "עמך", "בשתים", "אבל", "אומר", "לו", "הריני", "עמך", "למחצה", "ולשליש", "ולרביע:"]

abbrev mayJoin (byFraction bySum : Bool) : Bool := byFraction && !bySum

theorem textualCase (f : Bool) :
    ((words.drop 3).take 7 = ["לא", "יאמר", "אדם", "לחברו", "הריני", "עמך", "בסלע"]) ∧
    (mayJoin f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    ((words.drop 13).take 8 = ["אבל", "אומר", "לו", "הריני", "עמך", "למחצה", "ולשליש", "ולרביע:"]) ∧
    (mayJoin true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PartnersByFractionNotBySela
