import VerifiedTalmud.Catalog
/-! 91b:19–21. The first flag marks a fruit-bearing tree, the second that its wood is worth more than its fruit. Rabbi Ḥanina attributes his son’s death to cutting a fig tree before its time; Ravina permits cutting a fruit tree whose value as lumber exceeds its fruit. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama, and Ravina as the first Ravina, by the project’s conventions. Order 1 is cut before order 2. The baraita reads “for it is not a tree for food” as teaching that a barren tree is cut before a fruit tree. -/
namespace Talmud.FigTreeCutBeforeItsTime
open Catalog

def paragraph19 : List String := ["א\"ר", "חנינא", "לא", "שכיב", "שיבחת", "ברי", "אלא", "דקץ", "תאינתא", "בלא", "זמנה", "אמר", "רבינא", "ואם", "היה", "מעולה", "בדמים", "מותר"]
def paragraph20 : List String := ["תניא", "נמי", "הכי", "(דברים", "כ,", "כ)", "רק", "עץ", "אשר", "תדע", "זה", "אילן", "מאכל", "כי", "לא", "עץ", "מאכל", "הוא", "זה", "אילן", "סרק"]
def paragraph21 : List String := ["וכי", "מאחר", "שסופו", "לרבות", "כל", "דבר", "מה", "ת\"ל", "כי", "לא", "עץ", "מאכל", "להקדים", "סרק", "למאכל"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev mayCut (fruitTree lumberWorthMore : Bool) : Bool := !fruitTree || lumberWorthMore
abbrev cutOrder (fruitTree : Bool) : Nat := if fruitTree then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 1).take 1 = ["חנינא"]) else
  if p = «ravina-(i)» then decide ((words.drop 12).take 1 = ["רבינא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 11).take 7 = ["אמר", "רבינא", "ואם", "היה", "מעולה", "בדמים", "מותר"]) ∧
    (mayCut true w = w ∧ mayCut false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 51).take 3 = ["להקדים", "סרק", "למאכל"]) ∧
    (cutOrder false < cutOrder true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FigTreeCutBeforeItsTime
