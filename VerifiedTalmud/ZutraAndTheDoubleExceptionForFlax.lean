import VerifiedTalmud.Catalog
/-! 27b:7–8. Within the class of tree products the lighting exclusion and the positive tent classification select complementary sets. Outside that class neither predicate assigns a status. Among all assignments of the two attributes, only an item classified as both flax and a tree product has the positive tent classification while escaping the lighting exclusion. -/
namespace Talmud.ZutraAndTheDoubleExceptionForFlax
open Catalog

def paragraph7 : List String := ["מתני׳", "כל", "היוצא", "מן", "העץ", "אין", "מדליקין", "בו", "אלא", "פשתן", "וכל", "היוצא", "מן", "העץ", "אינו", "מטמא", "טומאת", "אהלים", "אלא", "פשתן:"]
def paragraph8 : List String := ["גמ׳", "מנלן", "דפשתן", "איקרי", "עץ", "אמר", "מר", "זוטרא", "דאמר", "קרא", "(יהושע", "ב,", "ו)", "והיא", "העלתם", "הגגה", "ותטמנם", "בפשתי", "העץ:"]

def words : List String := paragraph7 ++ paragraph8
def excluded (tree flax : Bool) := tree && !flax
def included (tree flax : Bool) := tree && flax

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 26).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase (t f : Bool) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 5).take 5 = ["אין", "מדליקין", "בו", "אלא", "פשתן"] ∧
     (words.drop 14).take 6 = ["אינו", "מטמא", "טומאת", "אהלים", "אלא", "פשתן:"]) ∧
    (excluded t f ≠ included t f ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

theorem consequence (t f : Bool) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 21).take 4 = ["מנלן", "דפשתן", "איקרי", "עץ"] ∧
     (words.drop 37).take 2 = ["בפשתי", "העץ:"]) ∧
    ((included t f = true ∧ excluded t f = false) ↔ f = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

end Talmud.ZutraAndTheDoubleExceptionForFlax
