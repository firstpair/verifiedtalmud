import VerifiedTalmud.Catalog
/-! 61b:18–19. The first flag marks Abaye’s reading, the second that the worship was out of love or fear. Abaye reads “one who worships” as including worship out of love or fear, so on his reading one is liable either way. The flags are as before. Rava explains “one who worships” as Rabbi Yirmeya does, the standard manner of worship, so without Abaye’s reading worship out of love or fear does not make one liable. -/
namespace Talmud.WorshipFromLoveOrFear
open Catalog

def paragraph18 : List String := ["ואמר", "אביי", "מנא", "אמינא", "לה", "דתנן", "העובד", "עבודת", "כוכבים", "אחד", "העובד", "כו'", "מאי", "לאו", "אחד", "העובד", "מאהבה", "ומיראה"]
def paragraph19 : List String := ["ורבא", "אמר", "לך", "לא", "כדמתרץ", "רבי", "ירמיה"]

def words : List String := paragraph18 ++ paragraph19
abbrev liable (abayeView fromLoveOrFear : Bool) : Bool := abayeView || !fromLoveOrFear

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 18).take 1 = ["ורבא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 23).take 2 = ["רבי", "ירמיה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 12).take 6 = ["מאי", "לאו", "אחד", "העובד", "מאהבה", "ומיראה"]) ∧
    (liable true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 18).take 7 = ["ורבא", "אמר", "לך", "לא", "כדמתרץ", "רבי", "ירמיה"]) ∧
    (liable false f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WorshipFromLoveOrFear
