import VerifiedTalmud.Catalog
/-! 57b:14–15. “Once” requires a single presentation, so the blood is mixed whatever the general view; the first flag marks Rabbi Yoshiya’s reading, the second the verse “once”. He reads “of the blood of the bull and of the blood of the goat” as mixed together. -/
namespace Talmud.MixedBloodOfBullAndGoat
open Catalog

def paragraph14 : List String := ["אפילו", "תימא", "רבי", "יונתן", "הוא", "שאני", "הכא", "דכתיב", "אחת"]
def paragraph15 : List String := ["תניא", "דלא", "כשנויין", "(ויקרא", "טז,", "יח)", "ולקח", "מדם", "הפר", "ומדם", "השעיר", "שיהיו", "מעורבין", "דברי", "רבי", "יאשיה"]

def words : List String := paragraph14 ++ paragraph15
abbrev mixed (yoshiahView onceVerse : Bool) := yoshiahView || onceVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 3).take 3 = ["יונתן", "הוא", "שאני"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 24).take 1 = ["יאשיה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 5).take 4 = ["שאני", "הכא", "דכתיב", "אחת"]) ∧
    (mixed y true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 15).take 7 = ["ולקח", "מדם", "הפר", "ומדם", "השעיר", "שיהיו", "מעורבין"]) ∧
    (mixed true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.MixedBloodOfBullAndGoat
