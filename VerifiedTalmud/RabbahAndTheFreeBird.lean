import VerifiedTalmud.Catalog
/-! 24a:5–7. Restrict the comparison to the two settings described. A roof can distinguish open and covered spaces for an ordinary bird, but the free bird erases that distinction outside the cage. In the modeled comparison the house and field have the same effect and the cage differs from both exactly in the special case singled out by Rabbah. -/
namespace Talmud.RabbahAndTheFreeBird
open Catalog

def paragraph5 : List String := ["אלא", "עופות", "אעופות", "קשיא", "וכי", "תימא", "הא", "נמי", "לא", "קשיא", "הא", "בביבר", "מקורה", "הא", "בביבר", "שאינו", "מקורה"]
def paragraph6 : List String := ["והא", "בית", "דכביבר", "מקורה", "דמי", "ובין", "לרבי", "יהודה", "ובין", "לרבנן", "צפור", "למגדל", "אין", "לבית", "לא"]
def paragraph7 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "הכא", "בצפור", "דרור", "עסקינן", "שאינה", "מקבלת", "מרות", "דתנא", "דבי", "ר'", "ישמעאל", "למה", "נקרא", "שמה", "צפור", "דרור", "שדרה", "בבית", "כבשדה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
def held (roof free cage : Bool) := cage || (roof && !free)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 33).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 2 = ["לרבי", "יהודה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 47).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (f c : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 3 = ["הא", "בביבר", "מקורה"] ∧
     (words.drop 27).take 5 = ["צפור", "למגדל", "אין", "לבית", "לא"] ∧
     (words.drop 41).take 3 = ["שאינה", "מקבלת", "מרות"]) ∧
    (held true f c ≠ held false f c ↔ f = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 51).take 2 = ["צפור", "דרור"] ∧
     (words.drop 53).take 3 = ["שדרה", "בבית", "כבשדה"]) ∧
    ((held true f false = held false f false ∧ held true f true ≠ held true f false) ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RabbahAndTheFreeBird
