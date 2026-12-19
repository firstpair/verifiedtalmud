import VerifiedTalmud.Catalog
/-! 10a:1–2. Each stricter. The flag says whether an ox; pays ransom. -/
namespace Talmud.OxVersusFire
open Catalog

def paragraph1 : List String := ["חומר", "בשור", "מבאש", "חומר", "באש", "מבשור"]
def paragraph2 : List String := ["חומר", "בשור", "מבאש", "שהשור", "משלם", "כופר", "וחייב", "בשלשים", "של", "עבד", "נגמר", "דינו", "אסור", "בהנאה", "מסרו", "לחרש", "שוטה", "וקטן", "חייב", "מה", "שאין", "כן", "באש", "חומר", "באש", "מבשור", "שהאש", "מועדת", "מתחילתה", "מה", "שאין", "כן", "בשור"]

def words : List String := paragraph1 ++ paragraph2
abbrev ransom4287 (ox : Bool) : Bool := ox

theorem textualCase  :
    ((words.drop 0).take 6 = ["חומר", "בשור", "מבאש", "חומר", "באש", "מבשור"]) ∧
    (ransom4287 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["שהשור", "משלם", "כופר"]) ∧
    (ransom4287 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OxVersusFire
