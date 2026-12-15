import VerifiedTalmud.Catalog
/-! 16b:12–13. First flag: the blood is visible; second: the water is visible. A large bird whose blood overwhelms the water, or a small one whose blood disappears in it, would leave one of them unseen. The flag marks a sparrow, the bird for which the Sages fixed the ratio of blood to water; with it both are always visible, so the case Rabbi Yirmeya imagines does not arise. -/
namespace Talmud.SparrowBloodAndTheWater
open Catalog

def paragraph12 : List String := ["בעא", "מיניה", "ר'", "ירמיה", "מר'", "זירא", "גדולה", "ומדחת", "את", "המים", "קטנה", "ונדחית", "מפני", "המים", "מהו"]
def paragraph13 : List String := ["א\"ל", "לאו", "אמינא", "לך", "לא", "תפיק", "נפשך", "לבר", "מהילכתא", "בצפור", "דרור", "שיערו", "רבנן", "אין", "לך", "גדולה", "שמדחת", "את", "המים", "ואין", "לך", "קטנה", "שנדחית", "מפני", "המים"]

def words : List String := paragraph12 ++ paragraph13
abbrev valid (bloodSeen waterSeen : Bool) : Bool := bloodSeen && waterSeen
abbrev seenWith (sparrow : Bool) : Bool := sparrow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 3).take 1 = ["ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 5).take 1 = ["זירא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 6).take 9 = ["גדולה", "ומדחת", "את", "המים", "קטנה", "ונדחית", "מפני", "המים", "מהו"]) ∧
    (valid true false = false ∧ valid false b = false ∧ valid true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 24).take 4 = ["בצפור", "דרור", "שיערו", "רבנן"]) ∧
    (valid (seenWith true) (seenWith true) = true ∧ valid (seenWith s) true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SparrowBloodAndTheWater
