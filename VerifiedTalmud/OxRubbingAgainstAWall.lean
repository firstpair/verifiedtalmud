import VerifiedTalmud.Catalog
/-! 44a:11–13. The first flag says the ox was forewarned for rubbing walls onto people, the second that it meant to kill. As Rav said of an ox forewarned to fall on people into pits, a forewarned ox makes its owner pay ransom. It rubbed against the wall for its own pleasure, as shown by its rubbing on after the wall fell; without intent to kill it is not put to death, although its owner pays. -/
namespace Talmud.OxRubbingAgainstAWall
open Catalog

def paragraph11 : List String := ["ואמאי", "הא", "תם", "הוא", "כדאמר", "רב", "במועד", "ליפול", "על", "בני", "אדם", "בבורות", "הכא", "נמי", "במועד", "להתחכך", "על", "בני", "אדם", "בכתלים"]
def paragraph12 : List String := ["אי", "הכי", "בר", "קטלא", "הוא", "בשלמא", "התם", "דחזא", "ירוקא", "ונפל", "אלא", "הכא", "מאי", "איכא", "למימר"]
def paragraph13 : List String := ["הכא", "נמי", "במתחכך", "בכותל", "להנאתו", "ומנא", "ידעינן", "דבתר", "דנפל", "קא", "מתחכך", "ביה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev ransomDue (forewarned intended : Bool) : Bool := forewarned
abbrev oxKilled (forewarned intended : Bool) : Bool := intended

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 3 = ["כדאמר", "רב", "במועד"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 14).take 6 = ["במועד", "להתחכך", "על", "בני", "אדם", "בכתלים"]) ∧
    (ransomDue true i = true ∧ ransomDue false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 35).take 5 = ["הכא", "נמי", "במתחכך", "בכותל", "להנאתו"]) ∧
    (oxKilled f false = false ∧ ransomDue true false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.OxRubbingAgainstAWall
