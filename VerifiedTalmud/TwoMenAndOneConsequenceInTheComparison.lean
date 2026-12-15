import VerifiedTalmud.Catalog
/-! 25a:6. Compare the verbs for taking back a former wife and entering a marriage with the suspected partner. Restrict the comparison to the consequence urged in this reply if the marriage took place. -/
namespace Talmud.TwoMenAndOneConsequenceInTheComparison
open Catalog

def words : List String := ["ואכתי", "מי", "דמי", "הכא", "בעל", "והתם", "בועל", "א\"ל", "שפיר", "דמי", "אהדדי", "הכא", "אמור", "רבנן", "לא", "יכנוס", "ואם", "כנס", "יוציא", "ה\"נ", "אמרי", "רבנן", "לא", "יחזיר", "ואם", "כנס", "יוציא"]

inductive Man where | former | suspected deriving DecidableEq
abbrev action : Man → String | .former => "יחזיר" | .suspected => "יכנוס"
abbrev response (m : Man) := (action m, "יוציא")

theorem textualCase  :
    ((words.drop 3).take 4 = ["הכא", "בעל", "והתם", "בועל"]) ∧
    ((response .former).1 ≠ (response .suspected).1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Man) :
    ((words.drop 14).take 5 = ["לא", "יכנוס", "ואם", "כנס", "יוציא"] ∧
     (words.drop 22).take 5 = ["לא", "יחזיר", "ואם", "כנס", "יוציא"]) ∧
    ((response m).2 = "יוציא") := by
  refine ⟨by decide, ?_⟩
  cases m <;> rfl

end Talmud.TwoMenAndOneConsequenceInTheComparison
