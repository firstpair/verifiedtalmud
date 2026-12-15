import VerifiedTalmud.Catalog
/-! 35b:11–12. Membership records the explicit examples of outside consumption intent. Milk is outside this first list. Apply Rava’s inference for consumption after disqualification arose separately. Compare the fetus and placenta with eggs and milk. -/
namespace Talmud.RavaDistinguishesIntentFromLiability
open Catalog

def paragraph11 : List String := ["רבא", "אמר", "אף", "אנן", "נמי", "תנינא", "השוחט", "את", "המוקדשים", "לאכול", "שליל", "או", "שיליא", "בחוץ", "לא", "פיגל", "והמולק", "את", "התורים", "לאכול", "ביציהם", "בחוץ", "לא", "פיגל"]
def paragraph12 : List String := ["והדר", "תני", "חלב", "המוקדשין", "וביצי", "תורים", "אין", "חייב", "עליהן", "משום", "פיגול", "נותר", "וטמא", "הא", "שליל", "ושיליא", "חייבים"]

def words : List String := paragraph11 ++ paragraph12
inductive Item where | fetus | placenta | eggs | milk deriving DecidableEq
open Item
abbrev liable : Item → Bool | fetus | placenta => true | eggs | milk => false
abbrev listedAsFailing (i : Item) := i ≠ milk

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["רבא", "אמר", "אף", "אנן", "נמי", "תנינא"] ∧
     (words.drop 9).take 7 = ["לאכול", "שליל", "או", "שיליא", "בחוץ", "לא", "פיגל"] ∧
     (words.drop 19).take 5 = ["לאכול", "ביציהם", "בחוץ", "לא", "פיגל"]) ∧
    (listedAsFailing fetus ∧ listedAsFailing placenta ∧ listedAsFailing eggs) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 26).take 15 = ["חלב", "המוקדשין", "וביצי", "תורים", "אין", "חייב", "עליהן", "משום", "פיגול", "נותר", "וטמא", "הא", "שליל", "ושיליא", "חייבים"]) ∧
    (liable fetus ∧ liable placenta ∧ liable eggs = false ∧ liable milk = false ∧ listedAsFailing fetus) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaDistinguishesIntentFromLiability
