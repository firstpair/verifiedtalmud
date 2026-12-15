import VerifiedTalmud.Catalog
/-! 7b:12–13. The first flag marks immersion, the second that the person is fit to bless before immersing. Rav Ḥisda says the rule of blessing before the act excludes immersion alone: one who was unfit blesses on coming up. The first flag marks the chain of verbal analogies, the second that the light is a lamp. Finding is learned from finding, finding from searching, searching from lamps, and lamps from a lamp, so the search is by a lamp. -/
namespace Talmud.LampForTheLeavenSearch
open Catalog

def paragraph12 : List String := ["אלא", "אמר", "רב", "חסדא", "חוץ", "מן", "הטבילה", "בלבד", "איתמר", "תניא", "נמי", "הכי", "טבל", "ועלה", "בעלייתו", "אומר", "ברוך", "אשר", "קדשנו", "במצותיו", "וצונו", "על", "הטבילה:"]
def paragraph13 : List String := ["לאור", "הנר", "וכו':", "מנא", "הני", "מילי", "אמר", "רב", "חסדא", "למדנו", "מציאה", "ממציאה", "ומציאה", "מחיפוש", "וחיפוש", "מחיפוש", "וחיפוש", "מנרות", "ונרות", "מנר"]

def words : List String := paragraph12 ++ paragraph13
abbrev blessingFirst (immersion fitWhenBlessing : Bool) : Bool := !immersion || fitWhenBlessing
abbrev searchByLamp (derivedFromVerses lightIsLamp : Bool) : Bool := derivedFromVerses && lightIsLamp

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "רב", "חסדא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 12).take 4 = ["טבל", "ועלה", "בעלייתו", "אומר"]) ∧
    (blessingFirst true false = false ∧ blessingFirst false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 32).take 5 = ["למדנו", "מציאה", "ממציאה", "ומציאה", "מחיפוש"]) ∧
    (searchByLamp true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LampForTheLeavenSearch
