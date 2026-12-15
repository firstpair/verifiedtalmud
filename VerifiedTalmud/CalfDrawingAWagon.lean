import VerifiedTalmud.Catalog
/-! 11b:1–2. The first flag marks hooves cut from the knee down, the second a calf kept to draw a wagon. Rav Pappa sets the baraita in the case of such a calf, which remains kosher. The first flag marks the day he shaves his beard, the second that he leaves or removes his lock. Both versions are taught, so either way it is the day of shaving his beard together with the lock. -/
namespace Talmud.CalfDrawingAWagon
open Catalog

def paragraph1 : List String := ["המנשר", "פרסותיה", "מן", "הארכובה", "ולמטה", "תרגמא", "רב", "פפא", "בעגלה", "המושכת", "בקרון:"]
def paragraph2 : List String := ["יום", "תגלחת", "זקנו:", "איבעיא", "להו", "היכי", "קתני", "יום", "תגלחת", "זקנו", "והנחת", "בלוריתו", "או", "דלמא", "יום", "תגלחת", "זקנו", "והעברת", "בלוריתו", "ת\"ש", "דתני'", "תרוייהו", "יום", "תגלחת", "זקנו", "והנחת", "בלוריתו", "יום", "תגלחת", "זקנו", "והעברת", "בלוריתו"]

def words : List String := paragraph1 ++ paragraph2
abbrev notTereifa (cutBelowKnee calfForWagon : Bool) : Bool := cutBelowKnee && calfForWagon
abbrev festivalDay (shavesBeard leavesOrCutsLock : Bool) : Bool := shavesBeard && leavesOrCutsLock

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 6).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 5).take 6 = ["תרגמא", "רב", "פפא", "בעגלה", "המושכת", "בקרון:"]) ∧
    (notTereifa true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 18).take 5 = ["יום", "תגלחת", "זקנו", "והנחת", "בלוריתו"]) ∧
    (festivalDay true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.CalfDrawingAWagon
