import VerifiedTalmud.Catalog
/-! 12b:2–3. The first flag marks residents who merged and the second an alley fixed with a side post rather than a cross beam. Without a merger, a throw into it is liable with a side post and exempt with a cross beam. He infers that after a merger one is liable even with a cross beam, and objects that a loaf cannot turn the alley into a private or public domain. The definition records the inference he attacks. -/
namespace Talmud.ThrowingIntoAnUnmergedAlley
open Catalog

def paragraph2 : List String := ["אמר", "רב", "יהודה", "מבוי", "שלא", "נשתתפו", "בו", "הכשירו", "בלחי", "הזורק", "לתוכו", "חייב", "הכשירו", "בקורה", "הזורק", "לתוכו", "פטור"]
def paragraph3 : List String := ["מתקיף", "לה", "רב", "ששת", "טעמא", "דלא", "נשתתפו", "בו", "הא", "נשתתפו", "בו", "אפילו", "הכשירו", "בקורה", "נמי", "חייב", "וכי", "ככר", "זו", "עשה", "אותו", "רשות", "היחיד", "או", "רשות", "הרבים"]

def words : List String := paragraph2 ++ paragraph3
abbrev liableThrow (merged sidePost : Bool) := merged || sidePost

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-sheshet» then decide ((words.drop 17).take 4 = ["מתקיף", "לה", "רב", "ששת"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 7).take 5 = ["הכשירו", "בלחי", "הזורק", "לתוכו", "חייב"]) ∧
    (liableThrow false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 25).take 8 = ["הא", "נשתתפו", "בו", "אפילו", "הכשירו", "בקורה", "נמי", "חייב"]) ∧
    (liableThrow true s = true ∧ (liableThrow m s = false ↔ m = false ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.ThrowingIntoAnUnmergedAlley
