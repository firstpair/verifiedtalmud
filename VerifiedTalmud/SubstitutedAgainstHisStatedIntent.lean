import VerifiedTalmud.Catalog
/-! 17a:9–10. The first flag marks that the act was a substitution, the second that it was done as he intended. Having said he would act intentionally and then acting without intent, he is flogged for a substitution and not for a consecration. The first flag marks one of the listed kinds, the second either step of substitution: becoming sacred as a substitute or making one. For a listed kind neither step takes effect. -/
namespace Talmud.SubstitutedAgainstHisStatedIntent
open Catalog

def paragraph9 : List String := ["רב", "ששת", "אמר", "באומר", "אכנס", "לבית", "זה", "ואקדיש", "ואמיר", "מדעתי", "ונכנס", "והמיר", "והקדיש", "שלא", "מדעתו", "גבי", "תמורה", "לקי", "גבי", "קדשים", "לא", "לקי"]
def paragraph10 : List String := ["ר\"א", "אומר", "הכלאים", "והטרפה", "וכו'", "אמר", "שמואל", "לא", "קדושין", "בתמורה", "ולא", "מקדישין", "לעשות", "תמורה"]

def words : List String := paragraph9 ++ paragraph10
abbrev flogged (substitution intended : Bool) : Bool := substitution || intended
abbrev sanctifies (listedKind step : Bool) : Bool := !listedKind && step

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 3 = ["רב", "ששת", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 27).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 7 = ["גבי", "תמורה", "לקי", "גבי", "קדשים", "לא", "לקי"]) ∧
    (flogged s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 29).take 7 = ["לא", "קדושין", "בתמורה", "ולא", "מקדישין", "לעשות", "תמורה"]) ∧
    (sanctifies true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SubstitutedAgainstHisStatedIntent
