import VerifiedTalmud.Catalog
/-! 18a:1–3. The full payment is for the rope: the first flag marks a rope smeared with dough, the second that the chickens pecked at it; then eating it is typical and paid in full. He holds the owner pays the full damage for pebbles, while the Rabbis require half; the flag marks Sumkhos’s view, and the baraita on the broken bucket follows him. -/
namespace Talmud.PebblesAndTheBucket
open Catalog

def paragraph1 : List String := ["בהתיז", "צרורות", "ובפלוגתא", "דסומכוס", "ורבנן", "קמיפלגי"]
def paragraph2 : List String := ["ת\"ש", "תרנגולין", "שהיו", "מחטטין", "בחבל", "דלי", "ונפסק", "החבל", "ונשבר", "הדלי", "משלמין", "נזק", "שלם", "שמע", "מינה", "בתר", "מעיקרא", "אזלינן", "תרגמא", "אחבל"]
def paragraph3 : List String := ["והא", "חבל", "משונה", "הוא", "דמאוס", "בלישה", "והא", "נשבר", "דלי", "קתני", "אלא", "סומכוס", "היא", "דאמר", "צרורות", "נזק", "שלם", "משלם"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev ropeEatenFull (ropeDirty peckedAtIt : Bool) := ropeDirty && peckedAtIt
abbrev pebblesPay (damage : Nat) (followsSumkhos : Bool) := if followsSumkhos then damage else damage / 2

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 37).take 2 = ["סומכוס", "היא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 24).take 2 = ["תרגמא", "אחבל"]) ∧
    (ropeEatenFull true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Nat) :
    (inPassage «sumkhos» = true ∧
     (words.drop 40).take 4 = ["צרורות", "נזק", "שלם", "משלם"]) ∧
    (pebblesPay d true = d ∧ pebblesPay 10 false = 5) := by
  refine ⟨by decide, ?_⟩
  simp [pebblesPay]

end Talmud.PebblesAndTheBucket
