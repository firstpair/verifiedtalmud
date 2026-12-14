import VerifiedTalmud.Catalog
/-! 32a:9–11. Let the longer interval include bringing, casting down and cutting, and the shorter only casting down and cutting. The Rabbi Ḥananya who gives the first measure is not linked. The flags mark a large animal and the measure taken from a large animal. -/
namespace Talmud.IntervalThatInvalidatesSlaughter
open Catalog

def paragraph9 : List String := ["רבי", "חנניא", "אמר", "כדי", "שיביא", "בהמה", "אחרת", "וישחוט", "יביא", "אפילו", "מעלמא", "נתת", "דבריך", "לשיעורין"]
def paragraph10 : List String := ["אמר", "רב", "פפא", "עומדת", "להטיל", "איכא", "בינייהו"]
def paragraph11 : List String := ["אמרי", "במערבא", "משמיה", "דרבי", "יוסי", "ברבי", "חנינא", "כדי", "שיגביהנה", "וירביצנה", "וישחוט", "דקה", "לדקה", "וגסה", "לגסה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev measureFits (largeAnimal largeMeasure : Bool) := largeAnimal == largeMeasure

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 14).take 4 = ["אמר", "רב", "פפא", "עומדת"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 25).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase (longer shorter bring cast cut : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 3).take 5 = ["כדי", "שיביא", "בהמה", "אחרת", "וישחוט"] ∧
     (words.drop 17).take 4 = ["עומדת", "להטיל", "איכא", "בינייהו"]) ∧
    (longer = bring + cast + cut → shorter = cast + cut → shorter ≤ longer ∧ longer - shorter = bring) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a m : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 32).take 4 = ["דקה", "לדקה", "וגסה", "לגסה"]) ∧
    (measureFits a m = true ↔ a = m) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

end Talmud.IntervalThatInvalidatesSlaughter
