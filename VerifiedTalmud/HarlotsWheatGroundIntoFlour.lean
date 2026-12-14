import VerifiedTalmud.Catalog
/-! 65b:19–21. Rav Yosef cites Guryon of Asporak: Beit Shammai forbid and Beit Hillel permit. The first flag marks Beit Shammai’s view, the second a hire that changed form (wheat to flour, olives to oil, grapes to wine). Rav Sheshet uses this to show that for Beit Shammai a changed item stays in its owner’s domain. The three gifts (wheat, olives, grapes) are forbidden for both schools; Beit Shammai read “even” to include the three changed products as well, Beit Hillel read “these” to exclude them. The flag marks Beit Shammai. -/
namespace Talmud.HarlotsWheatGroundIntoFlour
open Catalog

def paragraph19 : List String := ["מ\"מ", "קשיא", "א\"ר", "ששת", "הא", "מני", "ב\"ש", "היא", "דאמרי", "שינוי", "במקומו", "עומדת", "ולא", "קני"]
def paragraph20 : List String := ["דתניא", "נתן", "לה", "באתננה", "חיטין", "ועשאן", "סולת", "זיתים", "ועשאן", "שמן", "ענבים", "ועשאן", "יין", "תני", "חדא", "אסור", "ותני", "חדא", "מותר", "ואמר", "רב", "יוסף", "תני", "גוריון", "דמאספורק", "ב\"ש", "אוסרין", "ובית", "הלל", "מתירין"]
def paragraph21 : List String := ["מאי", "טעמא", "דבית", "שמאי", "דכתיב", "גם", "לרבות", "שינוייהם", "ובית", "הלל", "הם", "ולא", "שינוייהם"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev forbidden (shammai changed : Bool) := shammai || !changed
abbrev forbiddenForms (shammai : Bool) : Nat := if shammai then 6 else 3

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 2 = ["א\"ר", "ששת"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 33).take 3 = ["ואמר", "רב", "יוסף"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 41).take 3 = ["ובית", "הלל", "מתירין"]) ∧
    (forbidden false c = !c ∧ forbidden true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 50).take 2 = ["לרבות", "שינוייהם"]) ∧
    (forbiddenForms s = 3 + (if s then 3 else 0)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HarlotsWheatGroundIntoFlour
