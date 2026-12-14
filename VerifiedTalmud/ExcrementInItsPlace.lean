import VerifiedTalmud.Catalog
/-! 30a:2–3. The second flag records whether it is visible when he sits. The flag marks filth in its place rather than elsewhere on the body. -/
namespace Talmud.ExcrementInItsPlace
open Catalog

def paragraph2 : List String := ["אמר", "רב", "פפא", "צואה", "במקומה", "אסור", "לקרות", "ק\"ש", "היכי", "דמי", "אי", "דנראית", "פשיטא", "אי", "דלא", "נראית", "לא", "ניתנה", "תורה", "למלאכי", "השרת", "לא", "צריכא", "דיושב", "ונראית", "עומד", "ואינה", "נראית"]
def paragraph3 : List String := ["ומאי", "שנא", "מצואה", "על", "בשרו", "דאיתמר", "צואה", "על", "בשרו", "או", "שהיו", "ידיו", "בבית", "הכסא", "רב", "הונא", "אמר", "מותר", "לקרות", "ק\"ש", "ורב", "חסדא", "אמר", "אסור", "לקרות", "ק\"ש", "במקומה", "נפיש", "זוהמא", "שלא", "במקומה", "לא", "נפיש", "זוהמא"]

def words : List String := paragraph2 ++ paragraph3
abbrev pappaForbids (inPlace seenWhenSitting : Bool) := inPlace && seenWhenSitting
abbrev hunaPermits (inPlace : Bool) := !inPlace

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna» then decide ((words.drop 42).take 2 = ["רב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 48).take 2 = ["ורב", "חסדא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 23).take 5 = ["דיושב", "ונראית", "עומד", "ואינה", "נראית"]) ∧
    (pappaForbids true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 54).take 8 = ["במקומה", "נפיש", "זוהמא", "שלא", "במקומה", "לא", "נפיש", "זוהמא"]) ∧
    (hunaPermits p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ExcrementInItsPlace
