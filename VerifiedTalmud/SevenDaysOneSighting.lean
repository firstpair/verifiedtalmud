import VerifiedTalmud.Catalog
/-! 10b:5–6. The flags mark that the flow stopped and that it resumed. A flow that stops and resumes counts as two sightings, so the continuous case is the easier one. Rav Hilkiya bar Tovi is identified with the catalog’s Hilqiah b. Tobi. A continuous flow over any positive number of days, here seven, counts as one sighting. -/
namespace Talmud.SevenDaysOneSighting
open Catalog

def paragraph5 : List String := ["אמר", "רב", "חלקיה", "בר", "טובי", "תינוקת", "שלא", "הגיע", "זמנה", "לראות", "אפילו", "שופעת", "כל", "ז'", "אינה", "אלא", "ראיה", "אחת", "אפילו", "שופעת", "ולא", "מבעיא", "פוסקת", "אדרבה", "פוסקת", "הויא", "לה", "כשתי", "ראיות"]
def paragraph6 : List String := ["אלא", "תינוקת", "שלא", "הגיע", "זמנה", "לראות", "ושופעת", "כל", "ז'", "אינה", "אלא", "ראיה", "אחת"]

def words : List String := paragraph5 ++ paragraph6
abbrev twoSightings (stopped resumed : Bool) : Bool := stopped && resumed
abbrev sightingsOf (days : Nat) : Nat := min days 1

def inPassage (p : Person) : Bool :=
  if p = «hilqiah-b-tobi» then decide ((words.drop 0).take 5 = ["אמר", "רב", "חלקיה", "בר", "טובי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «hilqiah-b-tobi» = true ∧
     (words.drop 23).take 6 = ["אדרבה", "פוסקת", "הויא", "לה", "כשתי", "ראיות"]) ∧
    (twoSightings true true = true ∧ twoSightings false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Nat) :
    (inPassage «hilqiah-b-tobi» = true ∧
     (words.drop 35).take 7 = ["ושופעת", "כל", "ז'", "אינה", "אלא", "ראיה", "אחת"]) ∧
    (sightingsOf 7 = 1 ∧ (sightingsOf d = 1 ↔ 0 < d)) := by
  refine ⟨by decide, ?_⟩
  unfold sightingsOf
  omega

end Talmud.SevenDaysOneSighting
