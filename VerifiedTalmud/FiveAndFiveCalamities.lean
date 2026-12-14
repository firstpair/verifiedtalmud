import VerifiedTalmud.Catalog
/-! 26a:14. Five for each date. Take Tammuz as a month of 29 days, an assumption of the model. -/
namespace Talmud.FiveAndFiveCalamities
open Catalog

def words : List String := ["חמשה", "דברים", "אירעו", "את", "אבותינו", "בשבעה", "עשר", "בתמוז", "וחמשה", "בתשעה", "באב", "בשבעה", "עשר", "בתמוז"]

theorem textualCase (a b : Nat) :
    ((words.drop 0).take 8 = ["חמשה", "דברים", "אירעו", "את", "אבותינו", "בשבעה", "עשר", "בתמוז"]) ∧
    (a = 5 → b = 5 → a + b = 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Nat) :
    ((words.drop 8).take 3 = ["וחמשה", "בתשעה", "באב"]) ∧
    (t = 29 → (t - 17) + 9 = 21) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiveAndFiveCalamities
