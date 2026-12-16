import VerifiedTalmud.Catalog
/-! 13b:4. Rav Yehuda limits the equality to other transgressions. A priestly or anointed status makes no difference there. The ordinary priest and the anointed priest share the bull. An Israelite without priestly status belongs to the other group. -/
namespace Talmud.EqualAtonementAndDistinctOfferings
open Catalog

def words : List String := ["הא", "גופא", "קשיא", "קתני", "אחד", "ישראל", "ואחד", "כהנים", "ואחד", "כהן", "משוח", "והדר", "תני", "מה", "בין", "ישראל", "לכהנים", "ולכהן", "משוח", "אמר", "רב", "יהודה", "הכי", "קאמר", "אחד", "ישראל", "ואחד", "כהנים", "ואחד", "כהן", "משוח", "מתכפרין", "בשעיר", "המשתלח", "בשאר", "עבירות", "ואין", "חילוק", "ביניהן", "ומה", "בין", "ישראל", "לכהנים", "ולכהן", "משוח", "אלא", "שהפר", "מכפר", "על", "הכהנים", "על", "טומאת", "מקדש", "וקדשיו", "וכו'"]

abbrev source166 (temple priest anointed : Bool) := if temple then (if priest || anointed then "bull" else "goats") else "sent goat"

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 20).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (p a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 24).take 12 = ["אחד", "ישראל", "ואחד", "כהנים", "ואחד", "כהן", "משוח", "מתכפרין", "בשעיר", "המשתלח", "בשאר", "עבירות"]) ∧
    (source166 false p a = "sent goat") := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence (p a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 46).take 8 = ["שהפר", "מכפר", "על", "הכהנים", "על", "טומאת", "מקדש", "וקדשיו"]) ∧
    (source166 true p a = "bull" ↔ p = true ∨ a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.EqualAtonementAndDistinctOfferings
