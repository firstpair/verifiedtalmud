import VerifiedTalmud.Catalog
import VerifiedTalmud.RainAttribution
import VerifiedTalmud.MusafLeaderMentionsRain
/-! 4a:16. This formula introduces an alternative to the exchange between Rava and Abaye in 4a:14–15. Only the first account assigns the distinction to Abaye. Compare ordered times for mention and request. The continuation at 4b:1 gives Rava the distinction. In this reading Rabbi Eliezer remains possible when the text governs requesting rain and requesting is distinguished from mentioning. -/
namespace Talmud.TheOtherVersionOfTheRainQuestion
open Catalog

def words : List String := ["ואיכא", "דאמרי", "לימא"]

def context4bp1 : List String := ["רבי", "יהושע", "היא", "דאמר", "משעת", "הנחתו", "אמר", "רבא", "אפילו", "תימא", "רבי", "אליעזר", "שאלה", "לחוד", "והזכרה", "לחוד:"]
def context4ap15 : List String := ["א\"ל", "אביי", "אפילו", "תימא", "רבי", "אליעזר", "שאלה", "לחוד", "והזכרה", "לחוד"]
abbrev versions1744 := Talmud.RainAttribution.compatible
abbrev alternate1744 := Talmud.MusafLeaderMentionsRain.fitsEliezer
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context4bp1.drop 6).take 4 = ["אמר", "רבא", "אפילו", "תימא"]) else
  if p = «abaye» then decide ((context4ap15.drop 1).take 3 = ["אביי", "אפילו", "תימא"]) else
  false

theorem textualCase (m r : Nat) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["ואיכא", "דאמרי", "לימא"]) ∧
    ((versions1744 «abaye» m r ∧ ¬versions1744 «rava» m r) ↔ m < r) := by
  refine ⟨by decide, ?_⟩
  have ne : «rava» ≠ «abaye» := by decide
  simp [versions1744, Talmud.RainAttribution.compatible, ne, Ne.symm ne] <;> omega

theorem consequence (separate : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["ואיכא", "דאמרי", "לימא"]) ∧
    (alternate1744 separate true ≠ alternate1744 separate false ↔ separate = true) := by
  refine ⟨by decide, ?_⟩
  cases separate <;> decide

end Talmud.TheOtherVersionOfTheRainQuestion
