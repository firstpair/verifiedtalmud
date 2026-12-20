import VerifiedTalmud.Catalog
/-! 7a:18. The animal is alive, disqualified from the outset and initially consecrated for value. Let each flag allow deferral in the corresponding setting. Explaining persistent deferral in this one case requires all three allowances. Fix complete consecration at the later time. The continuing bar still prevents offering, although the animal can effect substitution. The passage attributes the same restriction to its substitute. -/
namespace Talmud.ThreeInferencesFromJointOwnership
open Catalog

def words : List String := ["שמע", "מינה", "תלת"]
def context7ap16 : List String := ["הא", "לא", "דמיא", "אלא", "להא", "דאמר", "רבי", "יוחנן", "בהמה", "של", "שני", "שותפין", "הקדיש", "חציה", "וחזר", "ולקחה", "והקדישה", "קדושה", "ואינה", "קריבה"]
def context7ap17 : List String := ["ועושה", "תמורה", "ותמורתה", "כיוצא", "בה"]
def context7bp1 : List String := ["ש\"מ", "בעלי", "חיים", "נדחים"]
def context7bp2 : List String := ["וש\"מ", "דחוי", "מעיקרא", "הוי", "דחוי", "וש\"מ", "יש", "דחוי", "בדמים"]


def persists (living initially monetary : Bool) :=
  living && initially && monetary
def eligible (consecrated excluded : Bool) := consecrated && !excluded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context7ap16.drop 5).take 3 = ["דאמר", "רבי", "יוחנן"]) else
  false

theorem threeLinks (l i m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context7ap16.drop 12).take 8 = ["הקדיש", "חציה", "וחזר", "ולקחה", "והקדישה", "קדושה", "ואינה", "קריבה"] ∧
     (context7bp1.drop 1).take 3 = ["בעלי", "חיים", "נדחים"] ∧
     (context7bp2.drop 1).take 4 = ["דחוי", "מעיקרא", "הוי", "דחוי"] ∧
     (context7bp2.drop 6).take 3 = ["יש", "דחוי", "בדמים"] ∧
     (words.drop 0).take 3 = ["שמע", "מינה", "תלת"]) ∧
    (persists l i m = false ↔ l = false ∨ i = false ∨ m = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases i <;> cases m <;> decide

theorem distinctStates (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context7ap16.drop 12).take 8 = ["הקדיש", "חציה", "וחזר", "ולקחה", "והקדישה", "קדושה", "ואינה", "קריבה"] ∧
     (context7ap17.drop 0).take 5 = ["ועושה", "תמורה", "ותמורתה", "כיוצא", "בה"] ∧
     (context7bp1.drop 1).take 3 = ["בעלי", "חיים", "נדחים"] ∧
     (words.drop 0).take 3 = ["שמע", "מינה", "תלת"]) ∧
    (eligible true d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ThreeInferencesFromJointOwnership
