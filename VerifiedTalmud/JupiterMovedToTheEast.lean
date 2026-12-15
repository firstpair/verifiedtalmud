import VerifiedTalmud.Catalog
/-! 156b:1. Because Jupiter (tzedek) stood in the west of his horoscope. The first flag marks Jupiter in the west, the second that God restores it to the east. Abraham is named only in the English, so the module names no one. I will restore it and set it in the east, as Isaiah 41:2 says “who has raised one from the east”; once restored, the sign no longer bars children. -/
namespace Talmud.JupiterMovedToTheEast
open Catalog

def words : List String := ["דקאי", "צדק", "במערב", "מהדרנא", "ומוקמינא", "ליה", "במזרח", "והיינו", "דכתיב", "(ישעיהו", "מא,", "ב)", "מי", "העיר", "ממזרח", "צדק", "יקראהו", "לרגלו"]

abbrev childless (jupiterWest restored : Bool) : Bool := jupiterWest && !restored

theorem textualCase (r : Bool) :
    ((words.drop 0).take 3 = ["דקאי", "צדק", "במערב"]) ∧
    (childless true false = true ∧ childless false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (w : Bool) :
    ((words.drop 4).take 3 = ["ומוקמינא", "ליה", "במזרח"]) ∧
    (childless w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.JupiterMovedToTheEast
