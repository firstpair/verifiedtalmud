import VerifiedTalmud.Catalog
/-! 24b:2–3. Use Rabbi Ḥama bar Ukva’s distinction. The tools signal that customers may handle the inner pots as well as the outer ones. Hold the display conditions fixed and compare the two locations. -/
namespace Talmud.PotterTradeSignal
open Catalog

def paragraph2 : List String := ["והיכא", "אתמר", "דרבי", "חמא", "בר", "עוקבא", "אהא", "דתנן", "הקדר", "שהניח", "קדירותיו", "וירד", "לשתות", "מים", "מן", "היאור", "הפנימיות", "טהורות", "והחיצונות", "טמאות"]
def paragraph3 : List String := ["והתניא", "אלו", "ואלו", "טמאות", "אמר", "רבי", "חמא", "בר", "עוקבא", "בשכלי", "אומנותו", "בידו", "מפני", "שיד", "הכל", "ממשמשת", "בהן"]

def words : List String := paragraph2 ++ paragraph3
abbrev suspect (outer tools : Bool) := outer || tools

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hamai-b-uqba» then decide ((words.drop 3).take 1 = ["חמא"]) else
  false

theorem textualCase (outer : Bool) :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     (words.drop 16).take 4 = ["הפנימיות", "טהורות", "והחיצונות", "טמאות"] ∧
     (words.drop 29).take 3 = ["בשכלי", "אומנותו", "בידו"]) ∧
    (suspect outer true ≠ suspect outer false ↔ outer = false) := by
  refine ⟨by decide, ?_⟩
  cases outer <;> decide

theorem consequence (tools : Bool) :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     (words.drop 21).take 3 = ["אלו", "ואלו", "טמאות"] ∧
     (words.drop 32).take 5 = ["מפני", "שיד", "הכל", "ממשמשת", "בהן"]) ∧
    (suspect true tools ≠ suspect false tools ↔ tools = false) := by
  refine ⟨by decide, ?_⟩
  cases tools <;> decide

end Talmud.PotterTradeSignal
