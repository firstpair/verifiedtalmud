import VerifiedTalmud.Catalog
/-! 14a:7–8. If the baraita follows Rabbi Yosei it excludes both Rabbi Meir and the Rabbis, which explains the emphatic word. The flags mark which views are excluded. It would exclude only Rabbi Meir, and “never” would be out of place. The flag marks whether Rabbi Meir’s view is excluded. -/
namespace Talmud.NeverLiableExcludesTwoViews
open Catalog

def paragraph7 : List String := ["אי", "הכי", "מאי", "לעולם", "אי", "אמרת", "בשלמא", "בשתיהן", "ובשניהן", "ורבי", "יוסי", "היא", "ולאפוקי", "מדר\"מ", "ומדרבנן", "קאתי", "היינו", "דקאמר", "לעולם"]
def paragraph8 : List String := ["אלא", "אי", "אמרת", "רבנן", "ולאפוקי", "מדר\"מ", "מאי", "לעולם"]

def words : List String := paragraph7 ++ paragraph8
abbrev excludedViews (meir rabbis : Bool) : Nat := (if meir then 1 else 0) + (if rabbis then 1 else 0)
abbrev saysNever (excluded : Nat) : Bool := decide (2 ≤ excluded)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 9).take 2 = ["ורבי", "יוסי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 4 = ["ובשניהן", "ורבי", "יוסי", "היא"]) ∧
    (saysNever (excludedViews true true) = true ∧ saysNever (excludedViews m false) = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 19).take 5 = ["אלא", "אי", "אמרת", "רבנן", "ולאפוקי"]) ∧
    (saysNever (excludedViews b false) = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.NeverLiableExcludesTwoViews
