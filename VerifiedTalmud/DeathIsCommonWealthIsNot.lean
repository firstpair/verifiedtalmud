import VerifiedTalmud.Catalog
/-! 30b:2–3. The flags mark that the poor man died and that he became rich. When he died the Sages let the arrangement continue with other poor people; when he became rich the householder no longer separates on his account. Event 0 is the poor man’s death, event 1 his becoming rich. The Sages enacted only for the common case: death is common, wealth is not. Rav Pappa adds the proverb that a report of a friend’s death is believed but not a report of his wealth. -/
namespace Talmud.DeathIsCommonWealthIsNot
open Catalog

def paragraph2 : List String := ["העשיר", "העני", "אין", "מפריש", "עליו", "וזכה", "הלה", "במה", "שבידו"]
def paragraph3 : List String := ["ורבנן", "מאי", "שנא", "למיתה", "דעבוד", "תקנתא", "ומאי", "שנא", "לעשירות", "דלא", "עבוד", "תקנתא", "מיתה", "שכיחא", "עשירות", "לא", "שכיחא", "אמר", "רב", "פפא", "היינו", "דאמרי", "אינשי", "חברך", "מית", "אשר", "איתעשר", "לא", "תאשר:"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayContinue (died rich : Bool) : Bool := died && !rich
abbrev ordinance (event : Nat) : Bool := event == 0

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 27).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 5 = ["העשיר", "העני", "אין", "מפריש", "עליו"]) ∧
    (mayContinue d true = false ∧ mayContinue true false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 21).take 5 = ["מיתה", "שכיחא", "עשירות", "לא", "שכיחא"]) ∧
    (ordinance 0 = true ∧ ordinance 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeathIsCommonWealthIsNot
