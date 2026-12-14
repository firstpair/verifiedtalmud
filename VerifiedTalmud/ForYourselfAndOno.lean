import VerifiedTalmud.Catalog
/-! 6b:3–6. The number is the master’s hold: two over a slave whose body he owns, one over a wife whose body he does not own. The phrase has power two since it frees a slave, so it suffices all the more for a wife. The flags record whether the slave was sold to a gentile and whether the master wrote him an ono, which Rav Sheshet explains as “when you flee from him I have no business with you.” The ono is itself his emancipation. The speaker of the preceding objection is given two attributions and is not linked. -/
namespace Talmud.ForYourselfAndOno
open Catalog

def paragraph3 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ת\"ש", "דתניא", "גופו", "של", "גט", "שחרור", "הרי", "אתה", "בן", "חורין", "הרי", "אתה", "לעצמך", "השתא", "ומה", "עבד", "כנעני", "דקני", "ליה", "גופיה", "כי", "א\"ל", "הרי", "אתה", "לעצמך", "לגמרי", "קא\"ל", "אשה", "דלא", "קני", "ליה", "גופה", "לא", "כ\"ש"]
def paragraph4 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "אמר", "לעבדו", "אין", "לי", "עסק", "בך", "מאי", "מי", "אמרינן", "אין", "לי", "עסק", "בך", "לגמרי", "קא\"ל", "או", "דילמא", "למלאכה", "קאמר", "ליה"]
def paragraph5 : List String := ["א\"ל", "ר\"נ", "לרב", "אשי", "ואמרי", "לה", "רב", "חנין", "מחוזאה", "לרב", "אשי", "ת\"ש", "המוכר", "עבדו", "לעובד", "כוכבים", "יצא", "לחירות", "וצריך", "גט", "שחרור", "מרבו", "ראשון"]
def paragraph6 : List String := ["אמר", "רשב\"ג", "בד\"א", "שלא", "כתב", "עליו", "אונו", "אבל", "כתב", "עליו", "אונו", "זהו", "שחרורו", "ה\"ד", "אונו", "אמר", "רב", "ששת", "דכתב", "ליה", "כשתברח", "ממנו", "אין", "לי", "עסק", "בך:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev hold (bodyOwned : Bool) : Nat := if bodyOwned then 2 else 1
abbrev releasedBy (power level : Nat) : Bool := decide (level ≤ power)
abbrev needsGet (soldToGentile wroteOno : Bool) := soldToGentile && !wroteOno

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  if p = «rav-sheshet» then decide ((words.drop 100).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 18).take 13 = ["ומה", "עבד", "כנעני", "דקני", "ליה", "גופיה", "כי", "א\"ל", "הרי", "אתה", "לעצמך", "לגמרי", "קא\"ל"]) ∧
    (hold false < hold true ∧ releasedBy 2 (hold true) = true ∧ releasedBy 2 (hold false) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s o : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 105).take 6 = ["כשתברח", "ממנו", "אין", "לי", "עסק", "בך:"]) ∧
    (needsGet s o = true ↔ s = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.ForYourselfAndOno
