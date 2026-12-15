import VerifiedTalmud.Catalog
/-! 29b:4–5. Oath 1 is “I will eat this loaf”, oath 2 “I will not eat it”. If he ate, the second, a vain oath, is broken. Rabbi Yirmeya teaches that if he did not eat, he broke the first oath on an utterance as well. -/
namespace Talmud.LoafOathsBrokenEitherWay
open Catalog

def paragraph4 : List String := ["שבועה", "שאוכל", "ככר", "זו", "שבועה", "שלא", "אוכלנה", "כו':", "השתא", "משום", "שבועת", "ביטוי", "מיחייב", "משום", "שבועת", "שוא", "לא", "מיחייב", "הרי", "יצתה", "שבועה", "לשוא"]
def paragraph5 : List String := ["אמר", "ר'", "ירמיה", "תני", "אף", "על", "שבועת", "ביטוי:"]

def words : List String := paragraph4 ++ paragraph5
abbrev violated (ate : Bool) (oath : Nat) : Bool := if oath = 1 then !ate else ate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 24).take 1 = ["ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 7 = ["שבועה", "שאוכל", "ככר", "זו", "שבועה", "שלא", "אוכלנה"]) ∧
    (violated true 2 = true ∧ violated true 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 25).take 4 = ["תני", "אף", "על", "שבועת"]) ∧
    (violated false 1 = true ∧ violated false 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LoafOathsBrokenEitherWay
