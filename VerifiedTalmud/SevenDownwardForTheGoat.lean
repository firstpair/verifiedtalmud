import VerifiedTalmud.Catalog
/-! 55a:8–9. The first flag marks upward sprinkling and the second that the goat follows the bull. Upward there is one either way. Rabbi Eliezer ben Ya’akov, whose school is cited earlier in the section, is not linked because the catalog lists two of that name. Following the bull, the goat receives seven downward sprinklings; the rejected inference from its own upward sprinkling would give one. -/
namespace Talmud.SevenDownwardForTheGoat
open Catalog

def paragraph8 : List String := ["או", "כלך", "לדרך", "זו", "נאמרו", "דמים", "למעלה", "בשעיר", "ונאמרו", "דמים", "למטה", "בשעיר", "מה", "למעלה", "בשעיר", "אחת", "אף", "למטה", "בשעיר", "אחת", "נראה", "למי", "דומה", "דנין", "מטה", "ממטה", "ואין", "דנין", "מטה", "מלמעלה"]
def paragraph9 : List String := ["אדרבה", "דנין", "גופו", "מגופו", "ואין", "דנין", "גופו", "מעלמא", "תלמוד", "לומר", "(ויקרא", "טז,", "טו)", "ועשה", "את", "דמו", "כאשר", "עשה", "לדם", "הפר", "שאין", "תלמוד", "לומר", "כאשר", "עשה", "ומה", "תלמוד", "לומר", "כאשר", "עשה", "שיהיו", "כל", "עשיותיו", "שוות", "כשם", "שלמטה", "בפר", "שבע", "כך", "למטה", "בשעיר", "שבע"]

def words : List String := paragraph8 ++ paragraph9
abbrev sprinkles (upward sameAsBull : Bool) : Nat := if upward then 1 else if sameAsBull then 7 else 1

theorem textualCase (b : Bool) :
    ((words.drop 12).take 8 = ["מה", "למעלה", "בשעיר", "אחת", "אף", "למטה", "בשעיר", "אחת"]) ∧
    (sprinkles true b = 1) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 64).take 8 = ["כשם", "שלמטה", "בפר", "שבע", "כך", "למטה", "בשעיר", "שבע"]) ∧
    (sprinkles false true = 7 ∧ sprinkles false true ≠ sprinkles true b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SevenDownwardForTheGoat
