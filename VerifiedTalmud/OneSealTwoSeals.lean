import VerifiedTalmud.Catalog
/-! 39a:19. A true flag marks the first group of four items. Two seals is the least number exceeding the one seal declared insufficient. The model has only the two groups named by the mnemonics. -/
namespace Talmud.OneSealTwoSeals
open Catalog

def words : List String := ["אמר", "רב", "חבי\"ת", "אסור", "בחותם", "אחד", "חמפ\"ג", "מותר", "בחותם", "אחד", "חלב", "בשר", "יין", "תכלת"]

abbrev sealsNeeded (strict : Bool) : Nat := if strict then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 3).take 3 = ["אסור", "בחותם", "אחד"]) ∧
    (sealsNeeded s ≤ 1 ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 7).take 3 = ["מותר", "בחותם", "אחד"]) ∧
    (sealsNeeded a = sealsNeeded b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OneSealTwoSeals
