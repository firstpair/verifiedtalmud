import VerifiedTalmud.Catalog
/-! 16a:20–21. The flag marks a virgin bride. One who marries a virgin is preoccupied and exempt; one who marries a widow is obligated. The obligation applies to optional pursuits like a journey, so one busy with a mitzva, such as the groom, is exempt. -/
namespace Talmud.GroomOfAVirginExempt
open Catalog

def paragraph20 : List String := ["חתן", "פטור", "מק\"ש:", "תנו", "רבנן", "בשבתך", "בביתך", "פרט", "לעוסק", "במצוה", "ובלכתך", "בדרך", "פרט", "לחתן", "מכאן", "אמרו", "הכונס", "את", "הבתולה", "פטור", "ואת", "האלמנה", "חייב"]
def paragraph21 : List String := ["מאי", "משמע", "אמר", "רב", "פפא", "כי", "דרך", "מה", "דרך", "רשות", "אף", "הכא", "נמי", "רשות"]

def words : List String := paragraph20 ++ paragraph21
abbrev exemptFromShema (virgin : Bool) : Bool := virgin
abbrev obligatedOnTheWay (optionalPursuit : Bool) : Bool := optionalPursuit

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 27).take 1 = ["פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 16).take 7 = ["הכונס", "את", "הבתולה", "פטור", "ואת", "האלמנה", "חייב"]) ∧
    (exemptFromShema true = true ∧ exemptFromShema false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 30).take 7 = ["מה", "דרך", "רשות", "אף", "הכא", "נמי", "רשות"]) ∧
    (obligatedOnTheWay true = true ∧ obligatedOnTheWay false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GroomOfAVirginExempt
