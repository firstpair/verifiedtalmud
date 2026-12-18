import VerifiedTalmud.Catalog
/-! 87a:5–6. Five payments. Liable for all. -/
namespace Talmud.PersonPaysFiveOxPaysDamage
open Catalog

def paragraph5 : List String := ["מתני׳", "זה", "חומר", "באדם", "מבשור", "שהאדם", "משלם", "נזק", "צער", "ריפוי", "שבת", "ובושת", "ומשלם", "דמי", "ולדות", "ושור", "אינו", "משלם", "אלא", "נזק", "ופטור", "מדמי", "ולדות"]
def paragraph6 : List String := ["המכה", "את", "אביו", "ואת", "אמו", "ולא", "עשה", "בהן", "חבורה", "וחובל", "בחבירו", "ביום", "הכפורים", "חייב", "בכולן"]

def words : List String := paragraph5 ++ paragraph6
abbrev payments3197 (person : Bool) : Nat := if person then 5 else 1

theorem textualCase  :
    ((words.drop 5).take 7 = ["שהאדם", "משלם", "נזק", "צער", "ריפוי", "שבת", "ובושת"]) ∧
    (payments3197 true = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 9 = ["המכה", "את", "אביו", "ואת", "אמו", "ולא", "עשה", "בהן", "חבורה"]) ∧
    (payments3197 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PersonPaysFiveOxPaysDamage
