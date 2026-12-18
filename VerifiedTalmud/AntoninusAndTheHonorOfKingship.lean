import VerifiedTalmud.Catalog
/-! 10b:7. The surrounding narrative and aligned English identify Antoninus as the unnamed subject serving Rabbi Yehuda HaNasi. The invitation is distinct from the two daily services. Rebbi objects on grounds of royal dignity. Antoninus answers with a wish about the world to come. Neither statement adds a completed act to the list. -/
namespace Talmud.AntoninusAndTheHonorOfKingship
open Catalog

def words : List String := ["כל", "יומא", "הוה", "משמש", "לרבי", "מאכיל", "ליה", "משקי", "ליה", "כי", "הוה", "בעי", "רבי", "למיסק", "לפוריא", "הוה", "גחין", "קמי", "פוריא", "א\"ל", "סק", "עילואי", "לפורייך", "אמר", "לאו", "אורח", "ארעא", "לזלזולי", "במלכותא", "כולי", "האי", "אמר", "מי", "ישימני", "מצע", "תחתיך", "לעולם", "הבא"]

inductive Service1244 where
  | food | drink | step
  deriving DecidableEq
open Service1244
abbrev daily1244 := [food,drink]
abbrev invitation1244 := («antoninus1»,«rabi»,step)

def inPassage (p : Person) : Bool :=
  if p = «antoninus1» then decide ((words.drop 0).take 4 = ["כל", "יומא", "הוה", "משמש"]) else
  if p = «rabi» then decide ((words.drop 4).take 1 = ["לרבי"]) else
  false

theorem textualCase  :
    (inPassage «antoninus1» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 9 = ["כל", "יומא", "הוה", "משמש", "לרבי", "מאכיל", "ליה", "משקי", "ליה"] ∧
     (words.drop 20).take 3 = ["סק", "עילואי", "לפורייך"]) ∧
    (invitation1244.1 = «antoninus1» ∧ invitation1244.2.1 = «rabi» ∧ invitation1244.2.2 ∉ daily1244) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Service1244) :
    (inPassage «antoninus1» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 23).take 8 = ["אמר", "לאו", "אורח", "ארעא", "לזלזולי", "במלכותא", "כולי", "האי"] ∧
     (words.drop 31).take 7 = ["אמר", "מי", "ישימני", "מצע", "תחתיך", "לעולם", "הבא"]) ∧
    (s ∉ daily1244 ↔ s = step) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AntoninusAndTheHonorOfKingship
