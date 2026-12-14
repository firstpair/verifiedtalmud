import VerifiedTalmud.Catalog
/-! 26a:6–7. He reads the double term as an ox the size of a bull. On that reading the proof fails. Ulla explains the Rabbis by the teaching of Rav Ḥisda. Gold recalls the calf, and an accuser cannot become a defender. -/
namespace Talmud.AccuserCannotDefend
open Catalog

def paragraph6 : List String := ["ורבנן", "כדרב", "מתנה", "דאמר", "רב", "מתנה", "מאי", "שור", "פר", "שהוא", "גדול", "כפר"]
def paragraph7 : List String := ["עולא", "אמר", "היינו", "טעמא", "דרבנן", "כדרב", "חסדא", "דאמר", "רב", "חסדא", "מפני", "מה", "אין", "כהן", "גדול", "נכנס", "בבגדי", "זהב", "לפני", "ולפנים", "לעבוד", "עבודה", "לפי", "שאין", "קטיגור", "נעשה", "סניגור"]

def words : List String := paragraph6 ++ paragraph7
abbrev provesShofar (readAsSize : Bool) := !readAsSize
abbrev mayServeInside (goldGarments : Bool) := !goldGarments

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 1).take 2 = ["כדרב", "מתנה"]) else
  if p = «ulla» then decide ((words.drop 12).take 2 = ["עולא", "אמר"]) else
  if p = «rav-chisda» then decide ((words.drop 17).take 2 = ["כדרב", "חסדא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 8).take 4 = ["פר", "שהוא", "גדול", "כפר"]) ∧
    (provesShofar r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 34).take 5 = ["לפי", "שאין", "קטיגור", "נעשה", "סניגור"]) ∧
    (mayServeInside g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AccuserCannotDefend
