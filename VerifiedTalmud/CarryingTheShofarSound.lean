import VerifiedTalmud.Catalog
/-! 34a:15–17. The shofar is used the way the animal carries it. The first flag marks blowing at the natural narrow end, the second a horn whose ends were reshaped. The first flag marks the verbal analogy to the proclamation Moses commanded, which was by voice; the second the reading that the shofar is carried by hand. With the analogy the verse speaks of sound. -/
namespace Talmud.CarryingTheShofarSound
open Catalog

def paragraph15 : List String := ["אלא", "מאי", "דרשי", "בהו", "והעברת", "כדרב", "מתנא", "דאמר", "רב", "מתנא", "והעברת", "דרך", "העברתו", "תעבירו", "דקאמר", "רחמנא", "נעבריה", "ביד"]
def paragraph16 : List String := ["ואידך", "דרב", "מתנא", "מדשני", "בדיבוריה"]
def paragraph17 : List String := ["תעבירו", "ביד", "לא", "מצית", "אמרת", "דגמר", "עברה", "עברה", "ממשה", "כתיב", "הכא", "והעברת", "שופר", "תרועה", "וכתיב", "התם", "(שמות", "לו,", "ו)", "ויצו", "משה", "ויעבירו", "קול", "במחנה", "מה", "להלן", "בקול", "אף", "כאן", "בקול"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev properShofar (narrowEndAtMouth reshaped : Bool) := narrowEndAtMouth && !reshaped
abbrev sounded (analogyToMoses handReading : Bool) := analogyToMoses || !handReading

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 5).take 5 = ["כדרב", "מתנא", "דאמר", "רב", "מתנא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 10).take 3 = ["והעברת", "דרך", "העברתו"]) ∧
    (properShofar true false = true ∧ properShofar n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 47).take 6 = ["מה", "להלן", "בקול", "אף", "כאן", "בקול"]) ∧
    (sounded true h = true ∧ sounded false true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.CarryingTheShofarSound
