import VerifiedTalmud.Catalog
/-! 24b:14–17. The flag marks a permanent floor; the number is the distance in cubits. Abaye reads the latter clause as speaking of a floor that is not permanent; the first flag marks winnowing with a shovel, the second a floor set up as a threshing place. -/
namespace Talmud.ThreshingFloorFiftyCubits
open Catalog

def paragraph14 : List String := ["מתני׳", "מרחיקין", "את", "גורן", "קבוע", "מן", "העיר", "חמשים", "אמה", "לא", "יעשה", "אדם", "גורן", "קבוע", "בתוך", "שלו", "אא\"כ", "יש", "לו", "חמשים", "אמה", "לכל", "רוח", "ומרחיק", "מנטיעותיו", "של", "חבירו", "ומנירו", "בכדי", "שלא", "יזיק:"]
def paragraph15 : List String := ["גמ׳", "מ\"ש", "רישא", "ומאי", "שנא", "סיפא", "אמר", "אביי", "סיפא", "אתאן", "לגורן", "שאינו", "קבוע"]
def paragraph16 : List String := ["היכי", "דמי", "גורן", "שאינו", "קבוע", "א\"ר", "יוסי", "בר'", "חנינא", "כל", "שאינו", "זורה", "ברחת"]
def paragraph17 : List String := ["רב", "אשי", "אמר", "מה", "טעם", "קאמר", "מאי", "טעמא", "מרחיקין", "גורן", "קבוע", "מן", "העיר", "חמשים", "אמה", "כדי", "שלא", "יזיק"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev farEnough (permanent : Bool) (cubits : Nat) : Bool := !permanent || 50 ≤ cubits
abbrev isPermanent (winnowsWithShovel : Bool) (claimed : Bool) : Bool := claimed && winnowsWithShovel

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 38).take 1 = ["אביי"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 50).take 1 = ["יוסי"]) else
  if p = «rav-ashi» then decide ((words.drop 58).take 1 = ["אשי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 1).take 8 = ["מרחיקין", "את", "גורן", "קבוע", "מן", "העיר", "חמשים", "אמה"]) ∧
    (farEnough true 49 = false ∧ farEnough true 50 = true ∧ farEnough false 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 53).take 4 = ["כל", "שאינו", "זורה", "ברחת"]) ∧
    (farEnough (isPermanent w true) 0 = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ThreshingFloorFiftyCubits
