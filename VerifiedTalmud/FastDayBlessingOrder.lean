import VerifiedTalmud.Catalog
/-! 15a:9–10. Number the blessings as the Mishnah does. The second blessing invokes the ancestors at the sea and names no individual. -/
namespace Talmud.FastDayBlessingOrder
open Catalog

def paragraph9 : List String := ["ואומר", "חותמיהן", "על", "הראשונה", "הוא", "אומר", "מי", "שענה", "את", "אברהם", "בהר", "המוריה", "הוא", "יענה", "אתכם", "וישמע", "בקול", "צעקתכם", "היום", "הזה", "ברוך", "אתה", "ה'", "גואל", "ישראל", "על", "השניה", "הוא", "אומר", "מי", "שענה", "את", "אבותינו", "על", "ים", "סוף", "הוא", "יענה", "אתכם", "וישמע", "קול", "צעקתכם", "היום", "הזה", "ברוך", "אתה", "ה'", "זוכר", "הנשכחות"]
def paragraph10 : List String := ["על", "השלישית", "הוא", "אומר", "מי", "שענה", "את", "יהושע", "בגלגל", "הוא", "יענה", "אתכם", "וישמע", "בקול", "צעקתכם", "היום", "הזה", "ברוך", "אתה", "ה'", "שומע", "תרועה", "על", "הרביעית", "הוא", "אומר", "מי", "שענה", "את", "שמואל", "במצפה", "הוא", "יענה", "אתכם", "וישמע", "בקול", "צעקתכם", "היום", "הזה", "ברוך", "אתה", "ה'", "שומע", "צעקה", "על", "החמישית", "הוא", "אומר", "מי", "שענה", "את", "אליהו", "בהר", "הכרמל", "הוא", "יענה", "אתכם", "וישמע", "בקול", "צעקתכם", "היום", "הזה", "ברוך", "אתה", "ה'", "שומע", "תפלה"]

def words : List String := paragraph9 ++ paragraph10
abbrev blessingOf (p : Person) : Option Nat := if p = «abraham» then some 1 else if p = «joshua» then some 3 else if p = «samuel-(prophet)» then some 4 else if p = «elijah» then some 5 else none

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 9).take 1 = ["אברהם"]) else
  if p = «joshua» then decide ((words.drop 56).take 1 = ["יהושע"]) else
  if p = «samuel-(prophet)» then decide ((words.drop 78).take 1 = ["שמואל"]) else
  if p = «elijah» then decide ((words.drop 100).take 1 = ["אליהו"]) else
  false

theorem textualCase  :
    (inPassage «abraham» = true ∧
     inPassage «joshua» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 6).take 6 = ["מי", "שענה", "את", "אברהם", "בהר", "המוריה"]) ∧
    (blessingOf «abraham» = some 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abraham» = true ∧
     inPassage «joshua» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 53).take 5 = ["מי", "שענה", "את", "יהושע", "בגלגל"] ∧
     (words.drop 75).take 5 = ["מי", "שענה", "את", "שמואל", "במצפה"] ∧
     (words.drop 97).take 6 = ["מי", "שענה", "את", "אליהו", "בהר", "הכרמל"]) ∧
    (blessingOf «joshua» = some 3 ∧ blessingOf «samuel-(prophet)» = some 4 ∧ blessingOf «elijah» = some 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FastDayBlessingOrder
