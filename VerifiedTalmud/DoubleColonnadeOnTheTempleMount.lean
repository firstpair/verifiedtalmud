import VerifiedTalmud.Catalog
/-! 13b:2–3. The loaves are placed as a public signal, so they must be visible: the first flag marks the roof, the second a hidden place. “Does he need to hide them?” A colonnade within a colonnade, modeled as an inner and an outer row: two rows. -/
namespace Talmud.DoubleColonnadeOnTheTempleMount
open Catalog

def paragraph2 : List String := ["ועוד", "אמר", "ר'", "יהודה", "שתי", "חלות", "כו':", "תני", "תנא", "קמיה", "דרב", "יהודה", "על", "גב", "האיצטבא", "א\"ל", "וכי", "להצניען", "הוא", "צריך", "תני", "על", "גג", "האיצטבא"]
def paragraph3 : List String := ["אמר", "רחבא", "אמר", "ר'", "יהודה", "הר", "הבית", "סטיו", "כפול", "היה", "תניא", "נמי", "הכי", "הר", "הבית", "סטיו", "כפול", "היה", "רבי", "יהודה", "אומר", "איסטוונית", "היתה", "נקראת", "סטיו", "לפנים", "מסטיו:"]

def words : List String := paragraph2 ++ paragraph3
abbrev visible (onRoof hidden : Bool) : Bool := onRoof && !hidden
abbrev rows (inner outer : Bool) : Nat := (if inner then 1 else 0) + (if outer then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 2 = ["דרב", "יהודה"]) else
  if p = «rahava» then decide ((words.drop 25).take 1 = ["רחבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 42).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rahava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 3 = ["על", "גג", "האיצטבא"]) ∧
    (visible true false = true ∧ visible false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rahava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 3 = ["סטיו", "כפול", "היה"]) ∧
    (rows true true = 2 ∧ rows true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoubleColonnadeOnTheTempleMount
