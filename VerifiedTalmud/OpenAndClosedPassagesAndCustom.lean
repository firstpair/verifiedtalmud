import VerifiedTalmud.Catalog
/-! 32a:4. The first flag marks that Rav follows custom and the second that the custom is to write the passages closed; together they show that the ruling concerned spacing. The first flag marks the closed custom and the second a requirement to write the passages open; the two conflict. -/
namespace Talmud.OpenAndClosedPassagesAndCustom
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "לרב", "יוסף", "ואת", "לא", "תסברא", "דכי", "אמר", "רב", "אריוח", "והא", "רב", "אית", "ליה", "מנהגא", "והאידנא", "נהוג", "עלמא", "בסתומות"]

abbrev concernsSpacing (followsCustom customClosed : Bool) := followsCustom && customClosed
abbrev noConflict (customClosed requiresOpen : Bool) := !(customClosed && requiresOpen)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "אביי", "לרב"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 3 = ["לרב", "יוסף", "ואת"]) else
  if p = «rav» then decide ((words.drop 8).take 4 = ["דכי", "אמר", "רב", "אריוח"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 4 = ["דכי", "אמר", "רב", "אריוח"]) ∧
    (concernsSpacing true c = c ∧ concernsSpacing false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 4 = ["והאידנא", "נהוג", "עלמא", "בסתומות"]) ∧
    (noConflict true r = !r ∧ noConflict false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.OpenAndClosedPassagesAndCustom
