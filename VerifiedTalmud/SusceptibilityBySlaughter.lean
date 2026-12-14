import VerifiedTalmud.Catalog
/-! 36b:4–5. The first flag selects Rabbi Shimon’s view, the second says the animal was slaughtered. On that view slaughter itself makes it susceptible, even to count first and second degrees. Rabbi Shimon is taken to be Rabbi Shimon bar Yoḥai. The first flag says the food came into contact with water, the second that the Sages decreed slaughter equivalent. Either makes it susceptible; slaughter does so only by rabbinic law. -/
namespace Talmud.SusceptibilityBySlaughter
open Catalog

def paragraph4 : List String := ["מתיב", "רב", "יוסף", "רבי", "שמעון", "אומר", "הוכשרו", "בשחיטה", "הוכשרו", "ואפילו", "למימני", "בהו", "ראשון", "ושני"]
def paragraph5 : List String := ["אמאי", "והא", "לאו", "אוכל", "הבא", "במים", "הוא", "א\"ל", "אביי", "עשאוהו", "כהכשר", "מים", "מדרבנן"]

def words : List String := paragraph4 ++ paragraph5
abbrev susceptibleBySlaughter (shimonView slaughtered : Bool) := shimonView && slaughtered
abbrev treatedAsWetted (wetted rabbinicDecree : Bool) := wetted || rabbinicDecree

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "יוסף"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 4 = ["רבי", "שמעון", "אומר", "הוכשרו"]) else
  if p = «abaye» then decide ((words.drop 21).take 3 = ["א\"ל", "אביי", "עשאוהו"]) else
  false

theorem textualCase (s k : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 2 = ["הוכשרו", "בשחיטה"]) ∧
    (susceptibleBySlaughter s k = true ↔ s = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases k <;> decide

theorem consequence (w r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 23).take 4 = ["עשאוהו", "כהכשר", "מים", "מדרבנן"]) ∧
    (treatedAsWetted w r = true ↔ w = true ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

end Talmud.SusceptibilityBySlaughter
