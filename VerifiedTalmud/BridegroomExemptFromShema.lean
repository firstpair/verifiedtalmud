import VerifiedTalmud.Catalog
/-! 11a:5–9. The first flag marks a voluntary journey, the second a preoccupied person. As the way is voluntary, only voluntary pursuits obligate; one on a mitzva is exempt. He is not preoccupied as the groom of a virgin is. -/
namespace Talmud.BridegroomExemptFromShema
open Catalog

def paragraph5 : List String := ["מאי", "משמע"]
def paragraph6 : List String := ["אמר", "רב", "פפא", "כי", "דרך", "מה", "דרך", "רשות", "אף", "כל", "רשות"]
def paragraph7 : List String := ["מי", "לא", "עסקינן", "דקא", "אזיל", "לדבר", "מצוה", "ואפילו", "הכי", "אמר", "רחמנא", "לקרי", "אם", "כן", "לכתוב", "רחמנא", "בשבת", "ובלכת", "מאי", "בשבתך", "ובלכתך", "בשבת", "דידך", "ובלכת", "דידך", "הוא", "דמחייבת", "הא", "דמצוה", "פטירת"]
def paragraph8 : List String := ["אי", "הכי", "אפילו", "כונס", "את", "האלמנה", "נמי"]
def paragraph9 : List String := ["האי", "טריד", "והאי", "לא", "טריד"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev exempt (voluntaryJourney preoccupied : Bool) : Bool := !voluntaryJourney || preoccupied

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 5).take 8 = ["כי", "דרך", "מה", "דרך", "רשות", "אף", "כל", "רשות"]) ∧
    (exempt false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 50).take 5 = ["האי", "טריד", "והאי", "לא", "טריד"]) ∧
    (exempt true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BridegroomExemptFromShema
