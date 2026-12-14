import VerifiedTalmud.Catalog
/-! 55a:2–3. Track direct kinship and a relationship formed by betrothal. Score an analogy only if both grounds are present. Compare the two candidates each having just one of the features invoked. -/
namespace Talmud.KinshipAnalogyIntersection
open Catalog

def paragraph2 : List String := ["ולילף", "מדודתו", "מה", "דודתו", "מן", "האב", "ולא", "מן", "האם", "אף", "כאן", "מן", "האב", "ולא", "מן", "האם", "מסתברא", "מאחותו", "הוה", "ליה", "למילף", "שכן", "קרובי", "עצמו", "מקרובי", "עצמו"]
def paragraph3 : List String := ["אדרבה", "מדודתו", "הוה", "ליה", "למילף", "שכן", "דבר", "על", "ידי", "קדושין", "מדבר", "שעל", "ידי", "קדושין", "אלא", "מאשת", "אח", "ילפינן", "דשכן", "דבר", "על", "ידי", "קדושין", "וקרובי", "עצמו"]

def words : List String := paragraph2 ++ paragraph3
abbrev sharesBoth (own marriage : Bool) := own && marriage

theorem textualCase (a b : Bool) :
    ((words.drop 40).take 11 = ["אלא", "מאשת", "אח", "ילפינן", "דשכן", "דבר", "על", "ידי", "קדושין", "וקרובי", "עצמו"]) ∧
    (sharesBoth a b = true ↔ (a,b) = (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    ((words.drop 21).take 5 = ["שכן", "קרובי", "עצמו", "מקרובי", "עצמו"] ∧
     (words.drop 32).take 8 = ["דבר", "על", "ידי", "קדושין", "מדבר", "שעל", "ידי", "קדושין"]) ∧
    (sharesBoth a (!a) = sharesBoth (!a) a ∧ sharesBoth a (!a) = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.KinshipAnalogyIntersection
