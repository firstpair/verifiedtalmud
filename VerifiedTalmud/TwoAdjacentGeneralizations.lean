import VerifiedTalmud.Catalog
/-! 44a:15–16. The first flag marks two generalizations, the second a detail written between them, and the third a detail written after both. The detail that follows them is placed between them, so the verse is read in the same way. -/
namespace Talmud.TwoAdjacentGeneralizations
open Catalog

def paragraph15 : List String := ["אלא", "(ויקרא", "ז,", "יח)", "מאם", "האכל", "יאכל"]
def paragraph16 : List String := ["הני", "תרי", "כללי", "דסמיכי", "אהדדי", "נינהו", "אמר", "רבא", "כדאמרי", "במערבא", "כל", "מקום", "שאתה", "מוצא", "שני", "כללות", "הסמוכים", "זה", "לזה", "-", "הטל", "פרט", "ביניהם", "ודונם", "בכלל", "ופרט."]

def words : List String := paragraph15 ++ paragraph16
abbrev readAsGeneralDetailGeneral (twoGenerals detailBetween detailFollows : Bool) := twoGenerals && (detailBetween || detailFollows)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 4 = ["אמר", "רבא", "כדאמרי", "במערבא"]) else
  false

theorem textualCase (b f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 3 = ["מאם", "האכל", "יאכל"]) ∧
    (readAsGeneralDetailGeneral true true f = true ∧ readAsGeneralDetailGeneral false b f = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 17).take 9 = ["כל", "מקום", "שאתה", "מוצא", "שני", "כללות", "הסמוכים", "זה", "לזה"]) ∧
    (readAsGeneralDetailGeneral true false true = true ∧ readAsGeneralDetailGeneral true false false = false ∧ readAsGeneralDetailGeneral t false true = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoAdjacentGeneralizations
