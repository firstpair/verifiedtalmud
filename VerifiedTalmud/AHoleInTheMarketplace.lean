import VerifiedTalmud.Catalog
/-! 41b:3–5. The first clause speaks of a hole in the marketplace. The first flag is that the blood flows down an incline into the hole; the second that it is the marketplace. One never slaughters into a hole; in his courtyard he slaughters outside it and the blood flows in, but not in the marketplace, lest he imitate heretics. The first flag is that the blood flows down an incline into the hole; the second that it is the marketplace. -/
namespace Talmud.AHoleInTheMarketplace
open Catalog

def paragraph3 : List String := ["אין", "שוחטין", "לגומא", "וכו':", "והא", "אמרת", "אין", "שוחטין", "לגומא", "כלל", "אמר", "אביי", "רישא", "בגומא", "שבשוק"]
def paragraph4 : List String := ["אמר", "ליה", "רבא", "והא", "מדקתני", "סיפא", "ובשוק", "לא", "יעשה", "כן", "מכלל", "דרישא", "לאו", "בשוק", "עסקינן"]
def paragraph5 : List String := ["אלא", "אמר", "רבא", "הכי", "קאמר", "אין", "שוחטין", "לגומא", "כל", "עיקר", "והרוצה", "לנקר", "חצרו", "כיצד", "הוא", "עושה", "עושה", "מקום", "חוץ", "לגומא", "ושוחט", "ודם", "שותת", "ויורד", "לגומא", "ובשוק", "לא", "יעשה", "כן", "שלא", "יחקה", "את", "הצדוקים"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev mayIntoHole (incline marketplace : Bool) : Bool := incline && !marketplace

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 11).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 17).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 3 = ["רישא", "בגומא", "שבשוק"]) ∧
    (mayIntoHole true true = false ∧ mayIntoHole false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 46).take 9 = ["עושה", "מקום", "חוץ", "לגומא", "ושוחט", "ודם", "שותת", "ויורד", "לגומא"]) ∧
    (mayIntoHole true false = true ∧ mayIntoHole false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AHoleInTheMarketplace
