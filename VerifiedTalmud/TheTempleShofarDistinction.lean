import VerifiedTalmud.Catalog
/-! 85a:4. Use the distinction offered by Ravina, leaving his numbered identity open. Compare the stated Shabbat precedent alone. A failure to match blocks this particular analogy without resolving the uncertain Festival case independently. -/
namespace Talmud.TheTempleShofarDistinction
open Catalog

def words : List String := ["אמר", "רבינא", "ולמאי", "דקאמרי", "רבנן", "נמי", "אית", "ליה", "פירכא", "מה", "לתקיעת", "שופר", "שכן", "ודאה", "דוחה", "שבת", "במקדש", "תאמר", "בכיסוי", "דליתיה", "כלל"]

inductive Duty where | shofar | covering deriving DecidableEq
abbrev overridesInTemple (d : Duty) := d = .shofar
abbrev comparable (x y : Duty) := (overridesInTemple x ↔ overridesInTemple y)

theorem textualCase  :
    ((words.drop 0).take 2 = ["אמר", "רבינא"] ∧
     (words.drop 13).take 4 = ["ודאה", "דוחה", "שבת", "במקדש"] ∧
     (words.drop 17).take 4 = ["תאמר", "בכיסוי", "דליתיה", "כלל"]) ∧
    (¬ comparable .shofar .covering) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Duty) :
    ((words.drop 9).take 8 = ["מה", "לתקיעת", "שופר", "שכן", "ודאה", "דוחה", "שבת", "במקדש"]) ∧
    (comparable .shofar d ↔ d = .shofar) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheTempleShofarDistinction
