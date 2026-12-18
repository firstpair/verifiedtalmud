import VerifiedTalmud.Catalog
/-! 30a:6. Count only immersions for the location exception. The first alone is outside the group on the roof of the Hall of Parva. Compare aggregate counts without imposing an order. Twice the roof count falls two short of the ten sanctifications. -/
namespace Talmud.TheFirstImmersionAndTheRoof
open Catalog

def words : List String := ["מתני׳", "אין", "אדם", "נכנס", "לעזרה", "לעבודה", "אפילו", "טהור", "עד", "שיטבול", "חמש", "טבילות", "ועשרה", "קדושין", "טובל", "כ\"ג", "ומקדש", "בו", "ביום", "וכולן", "בקדש", "על", "בית", "הפרוה", "חוץ", "מזו", "בלבד", "פרסו", "סדין", "של", "בוץ", "בינו", "לבין", "העם", "קידש", "ידיו", "ורגליו"]

abbrev counts2100 (roof other sanctifications : Nat) := roof + other = 5 ∧ other = 1 ∧ sanctifications = 10

theorem textualCase (r o s : Nat) :
    ((words.drop 10).take 4 = ["חמש", "טבילות", "ועשרה", "קדושין"] ∧
     (words.drop 19).take 8 = ["וכולן", "בקדש", "על", "בית", "הפרוה", "חוץ", "מזו", "בלבד"]) ∧
    (counts2100 r o s → r = 4 ∧ r + 1 = o + r) := by
  refine ⟨by decide, ?_⟩
  unfold counts2100
  omega

theorem consequence (r o s : Nat) :
    ((words.drop 10).take 9 = ["חמש", "טבילות", "ועשרה", "קדושין", "טובל", "כ\"ג", "ומקדש", "בו", "ביום"]) ∧
    (counts2100 r o s → 2 * r + 2 = s ∧ 2 * (r+o) = s) := by
  refine ⟨by decide, ?_⟩
  unfold counts2100
  omega

end Talmud.TheFirstImmersionAndTheRoof
