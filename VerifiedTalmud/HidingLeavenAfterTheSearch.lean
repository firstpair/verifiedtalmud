import VerifiedTalmud.Catalog
/-! 9b:8–9. Leaven is counted in pieces. A marten could take a piece, and then he would need to search again. He might leave ten and find nine, and then must search again; finding all ten needs no search. -/
namespace Talmud.HidingLeavenAfterTheSearch
open Catalog

def paragraph8 : List String := ["תניא", "כוותיה", "דרבא", "הרוצה", "לאכול", "חמץ", "אחר", "בדיקה", "כיצד", "יעשה", "מה", "שמשייר", "יניחנו", "בצנעה", "שלא", "תבוא", "חולדה", "ותיטול", "בפנינו", "ויהא", "צריך", "בדיקה", "אחריו"]
def paragraph9 : List String := ["רב", "מרי", "אמר", "גזירה", "שמא", "יניח", "עשר", "וימצא", "תשע:"]

def words : List String := paragraph8 ++ paragraph9
abbrev needsSearch (placed found : Nat) : Bool := decide (found < placed)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["דרבא"]) else
  if p = «rav-mari-b-rachel» then decide ((words.drop 23).take 2 = ["רב", "מרי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 14).take 9 = ["שלא", "תבוא", "חולדה", "ותיטול", "בפנינו", "ויהא", "צריך", "בדיקה", "אחריו"]) ∧
    (needsSearch 1 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 27).take 4 = ["שמא", "יניח", "עשר", "וימצא"]) ∧
    (needsSearch 10 9 = true ∧ needsSearch 10 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HidingLeavenAfterTheSearch
