import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8b:12. The flags mark a sunny day and Shabbat. On Shabbat the poor, who do not work, enjoy the sun, so the saying needs both. The first flag marks a day of rain and the second a coin as small as a peruta. The word “even” means the blessing does not depend on the size of the sum. -/
namespace Talmud.SabbathSunAndRainBlessing
open Catalog

def words : List String := ["ואמר", "רבי", "יצחק", "שמש", "בשבת", "צדקה", "לעניים", "שנאמר", "(מלאכי", "ג,", "כ)", "וזרחה", "לכם", "יראי", "שמי", "שמש", "צדקה", "ומרפא", "ואמר", "רבי", "יצחק", "גדול", "יום", "הגשמים", "שאפילו", "פרוטה", "שבכיס", "מתברכת", "בו", "שנאמר", "(דברים", "כח,", "יב)", "לתת", "מטר", "ארצך", "בעתו", "ולברך", "את", "כל", "מעשה", "ידיך"]

abbrev charityForPoor (sunny shabbat : Bool) : Bool := sunny && shabbat
abbrev purseBlessed (rainDay smallCoin : Bool) : Bool := rainDay || (smallCoin && rainDay)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 4 = ["ואמר", "רבי", "יצחק", "שמש"]) else
  false


def participant (p : Person) : Bool :=
  if p = «malachi» then decide ((words.drop 8).take 3 = ["(מלאכי", "ג,", "כ)"]) else
  false

theorem textualCase (s : Bool) :
    (participant «malachi» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     (words.drop 3).take 4 = ["שמש", "בשבת", "צדקה", "לעניים"]) ∧
    (charityForPoor true true = true ∧ charityForPoor s false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (participant «malachi» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     (words.drop 24).take 5 = ["שאפילו", "פרוטה", "שבכיס", "מתברכת", "בו"]) ∧
    (purseBlessed true c = true ∧ purseBlessed false c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SabbathSunAndRainBlessing
