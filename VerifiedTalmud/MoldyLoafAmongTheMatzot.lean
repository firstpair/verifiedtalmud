import VerifiedTalmud.Catalog
/-! 7a:6–7. The flags mark that the loaf is known to be leaven and that matza is the majority. A known leaven loaf stays forbidden; an unknown one is permitted when matza is the majority. The flags mark that the loaf is unidentified and that the last loaf placed was matza. One could follow the last loaf, which on Passover is matza. -/
namespace Talmud.MoldyLoafAmongTheMatzot
open Catalog

def paragraph6 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "אמר", "רב", "הפת", "שעיפשה", "כיון", "שרבתה", "מצה", "מותרת", "היכי", "דמי", "אילימא", "דידע", "בה", "דחמץ", "היא", "כי", "רבתה", "מצה", "מאי", "הוי"]
def paragraph7 : List String := ["אלא", "דלא", "ידעינן", "בה", "אי", "חמץ", "הוא", "אי", "מצה", "הוא", "מאי", "איריא", "כי", "רבתה", "מצה", "אפילו", "כי", "לא", "רבתה", "מצה", "נמי", "ניזיל", "בתר", "בתרא"]

def words : List String := paragraph6 ++ paragraph7
abbrev permittedLoaf (knownLeaven matzaMajority : Bool) : Bool := !knownLeaven && matzaMajority
abbrev followLast (unknown lastWasMatza : Bool) : Bool := unknown && lastWasMatza

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 0).take 5 = ["אמר", "רבה", "בר", "רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 4).take 4 = ["הונא", "אמר", "רב", "הפת"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 6 = ["הפת", "שעיפשה", "כיון", "שרבתה", "מצה", "מותרת"]) ∧
    (permittedLoaf true m = false ∧ permittedLoaf false true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 46).take 3 = ["ניזיל", "בתר", "בתרא"]) ∧
    (followLast true true = true ∧ followLast false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.MoldyLoafAmongTheMatzot
