import VerifiedTalmud.Catalog
/-! 56b:1–2. Three ways. Three, one for refutation. -/
namespace Talmud.ThreeBrothersOneTestimony
open Catalog

def paragraph1 : List String := ["משלשין", "ביניהם"]
def paragraph2 : List String := ["שלשה", "אחים", "ואחד", "מצטרף", "עמהם", "הרי", "אלו", "שלש", "עדיות", "והן", "עדות", "אחת", "להזמה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev testimonies5301 : Nat := 3

theorem textualCase  :
    ((words.drop 0).take 2 = ["משלשין", "ביניהם"]) ∧
    (testimonies5301 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 8 = ["הרי", "אלו", "שלש", "עדיות", "והן", "עדות", "אחת", "להזמה:"]) ∧
    (testimonies5301 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeBrothersOneTestimony
