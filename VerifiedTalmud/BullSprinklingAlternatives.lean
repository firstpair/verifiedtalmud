import VerifiedTalmud.Catalog
/-! 55a:10–11. Seven downward sprinklings are already established. The first inference sets the upward count at one, as for the goat. The alternative copies the downward count of the bull to its upward count. The baraita goes on to prefer the first inference. -/
namespace Talmud.BullSprinklingAlternatives
open Catalog

def paragraph10 : List String := ["למדנו", "כמה", "למטה", "בפר", "ובשעיר", "שבע", "למעלה", "בפר", "איני", "יודע", "כמה", "והריני", "דן", "נאמרו", "דמים", "למעלה", "בשעיר", "ונאמרו", "דמים", "למעלה", "בפר", "מה", "למעלה", "בשעיר", "אחת", "אף", "למעלה", "בפר", "אחת"]
def paragraph11 : List String := ["או", "כלך", "לדרך", "זו", "נאמרו", "דמים", "למטה", "בפר", "ונאמרו", "דמים", "למעלה", "בפר", "מה", "למטה", "בפר", "שבע", "אף", "למעלה", "בפר", "שבע", "נראה", "למי", "דומה", "דנין", "מעלה", "ממעלה", "ואין", "דנין", "מעלה", "ממטה"]

def words : List String := paragraph10 ++ paragraph11


theorem textualCase (u d : Nat) :
    ((words.drop 21).take 8 = ["מה", "למעלה", "בשעיר", "אחת", "אף", "למעלה", "בפר", "אחת"]) ∧
    (u = 1 → d = 7 → u + d = 8) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (u d : Nat) :
    ((words.drop 41).take 8 = ["מה", "למטה", "בפר", "שבע", "אף", "למעלה", "בפר", "שבע"]) ∧
    (u = 7 → d = 7 → u + d = 14 ∧ u + d ≠ 8) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BullSprinklingAlternatives
