import VerifiedTalmud.Catalog
/-! 38a:12, 38a:13–14. Assume the population under discussion. Represent the three additional descriptions as possibly overlapping, with no double counting in the membership test. Treat addressing someone face to face and audibly as two jointly required comparisons with ordinary conversation. A rule accepting either alone admits both mismatches. -/
namespace Talmud.ThreeImplicationsOfSayToThem
open Catalog

def paragraph12 : List String := ["תניא", "אידך", "כה", "תברכו", "את", "בני", "ישראל", "אין", "לי", "אלא", "בני", "ישראל", "גרים", "נשים", "ועבדים", "משוחררים", "מנין", "ת\"ל", "(במדבר", "ו,", "כג)", "אמור", "להם", "לכולהו"]
def paragraph13 : List String := ["תניא", "אידך", "כה", "תברכו", "פנים", "כנגד", "פנים", "אתה", "אומר", "פנים", "כנגד", "פנים", "או", "אינו", "אלא", "פנים", "כנגד", "עורף", "ת\"ל", "אמור", "להם", "כאדם", "האומר", "לחבירו"]
def paragraph14 : List String := ["תניא", "אידך", "כה", "תברכו", "בקול", "רם", "או", "אינו", "אלא", "בלחש", "ת\"ל", "אמור", "להם", "כאדם", "שאומר", "לחבירו"]
def words : List String := paragraph12 ++ paragraph13 ++ paragraph14

def included (narrow convert woman freed : Bool) := !narrow || !(convert || woman || freed)
def address (facing voice : Bool) := facing && voice

theorem addressees (c w f : Bool) :
    ((words.drop 7).take 10 = ["אין", "לי", "אלא", "בני", "ישראל", "גרים", "נשים", "ועבדים", "משוחררים", "מנין"] ∧
     (words.drop 21).take 3 = ["אמור", "להם", "לכולהו"]) ∧
    (included false c w f ≠ included true c w f ↔ c = true ∨ w = true ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> cases f <;> decide

theorem mannerOfAddress (f v : Bool) :
    ((words.drop 28).take 3 = ["פנים", "כנגד", "פנים"] ∧
     (words.drop 52).take 6 = ["בקול", "רם", "או", "אינו", "אלא", "בלחש"]) ∧
    (address f v ≠ (f || v) ↔ f ≠ v) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases v <;> decide

end Talmud.ThreeImplicationsOfSayToThem
