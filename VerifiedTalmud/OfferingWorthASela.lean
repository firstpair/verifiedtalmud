import VerifiedTalmud.Catalog
/-! 107b:7–8. A true flag would mean both refer to the same place. The Gemara denies a dispute on that ground. The teaching states that only a lamb is offered at that price. -/
namespace Talmud.OfferingWorthASela
open Catalog

def paragraph7 : List String := ["גמ׳", "ולא", "פליגי", "מר", "כי", "אתריה", "ומר", "כי", "אתריה:"]
def paragraph8 : List String := ["תנו", "רבנן", "הרי", "עלי", "עולה", "בסלע", "למזבח", "יביא", "כבש", "שאין", "לך", "דבר", "שקרב", "בסלע", "לגבי", "מזבח", "אלא", "כבש", "שקרב", "בסלע", "פירשתי", "ואיני", "יודע", "מה", "פירשתי", "יביא", "מכל", "דבר", "שקרב", "בסלע", "לגבי", "מזבח:"]

def words : List String := paragraph7 ++ paragraph8
abbrev disagree (samePlace : Bool) := samePlace

theorem textualCase (p : Bool) :
    ((words.drop 3).take 6 = ["מר", "כי", "אתריה", "ומר", "כי", "אתריה:"]) ∧
    (disagree p = false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (kinds : Nat) :
    ((words.drop 18).take 9 = ["שאין", "לך", "דבר", "שקרב", "בסלע", "לגבי", "מזבח", "אלא", "כבש"]) ∧
    (kinds = 1 → kinds - 1 = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OfferingWorthASela
