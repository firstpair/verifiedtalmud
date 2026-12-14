import VerifiedTalmud.Catalog
/-! 11a:13–14. Rav Pappa: the horse on which the king rode, like his personal utensils. The flags mark a king’s animal and one he rode. A cut that renders the animal a tereifa is forbidden; one that does not is permitted. The first flag marks a cut that renders it a tereifa. -/
namespace Talmud.HorseTheKingRode
open Catalog

def paragraph13 : List String := ["ומידי", "אחרינא", "לא", "והתניא", "עוקרין", "על", "המלכים", "ואין", "בו", "משום", "דרכי", "האמורי", "אמר", "רב", "פפא", "סוס", "שרכב", "עליו"]
def paragraph14 : List String := ["ובהמה", "טהורה", "לא", "והתניא", "עיקור", "שיש", "בה", "טריפה", "אסור", "ושאין", "בה", "טריפה", "מותר", "ואיזהו", "עיקור", "שאין", "בה", "טריפה"]

def words : List String := paragraph13 ++ paragraph14
abbrev hamstringAllowed (kings ridden : Bool) := kings && ridden
abbrev allowedCut (makesTereifa other : Bool) := !makesTereifa || other

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 12).take 4 = ["אמר", "רב", "פפא", "סוס"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 4).take 8 = ["עוקרין", "על", "המלכים", "ואין", "בו", "משום", "דרכי", "האמורי"]) ∧
    (hamstringAllowed true r = r ∧ hamstringAllowed false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 22).take 5 = ["עיקור", "שיש", "בה", "טריפה", "אסור"]) ∧
    (allowedCut true o = o ∧ allowedCut false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.HorseTheKingRode
