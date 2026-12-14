import VerifiedTalmud.Catalog
/-! 71b:11–13. He is exempt, since the offering is valid for its fit eaters. The first flag marks fit eaters, the second unfit ones. A visible blemish he should have checked makes him liable; a hidden defect exempts him. The first flag marks a detectable defect, the second slaughter on Shabbat. -/
namespace Talmud.SlaughteredForImproperEaters
open Catalog

def paragraph11 : List String := ["רבי", "מאיר", "אומר", "אף", "השוחט", "לשם", "אימורי", "ציבור", "פטור"]
def paragraph12 : List String := ["שחטו", "שלא", "לאוכליו", "ושלא", "למנויו", "לערלין", "ולטמאין", "חייב", "לאוכליו", "ושלא", "לאוכליו", "למנויו", "ושלא", "למנויו", "למולין", "ולערלים", "לטמאין", "ולטהורין", "פטור"]
def paragraph13 : List String := ["שחטו", "ונמצא", "בעל", "מום", "חייב", "שחטו", "ונמצא", "טריפה", "בסתר", "פטור"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev liableChatat (properEaters improperEaters : Bool) := improperEaters && !properEaters
abbrev liableFoundDefect (defectDetectable slaughteredOnSabbath : Bool) := defectDetectable && slaughteredOnSabbath

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 4 = ["רבי", "מאיר", "אומר", "אף"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 11 = ["לאוכליו", "ושלא", "לאוכליו", "למנויו", "ושלא", "למנויו", "למולין", "ולערלים", "לטמאין", "ולטהורין", "פטור"]) ∧
    (liableChatat true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 33).take 5 = ["שחטו", "ונמצא", "טריפה", "בסתר", "פטור"]) ∧
    (liableFoundDefect false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SlaughteredForImproperEaters
