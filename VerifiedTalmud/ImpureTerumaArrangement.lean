import VerifiedTalmud.Catalog
/-! 142a:8. The flag is true when the pure produce lies on top. The restricted rule stands for Rav Ḥisda’s statement, which is given before this paragraph. -/
namespace Talmud.ImpureTerumaArrangement
open Catalog

def words : List String := ["מיתיבי", "מטלטלין", "תרומה", "טמאה", "עם", "הטהורה", "ועם", "החולין", "בין", "שטהורה", "למעלה", "וטמאה", "למטה", "בין", "שטמאה", "למעלה", "וטהורה", "למטה", "תיובתא", "דרב", "חסדא"]

abbrev movable (_pureOnTop : Bool) := true
abbrev restricted (pureOnTop : Bool) := pureOnTop

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 20).take 1 = ["חסדא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 8).take 10 = ["בין", "שטהורה", "למעלה", "וטמאה", "למטה", "בין", "שטמאה", "למעלה", "וטהורה", "למטה"]) ∧
    (movable p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 18).take 3 = ["תיובתא", "דרב", "חסדא"]) ∧
    (restricted p ≠ movable p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ImpureTerumaArrangement
