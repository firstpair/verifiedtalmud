import VerifiedTalmud.Catalog
/-! 10a:3–4. Against him alone: death only; naming the daughter of so-and-so harms her father’s money too: death and payment. Their testimony would have cost the owner his ox, which they repay; testimony touching only the defendant brings no payment. The flags mark harm to another’s property and testimony against the defendant alone. -/
namespace Talmud.RefutedWitnessesDeathAndMoney
open Catalog

def paragraph3 : List String := ["ואמר", "רבא", "פלוני", "בא", "על", "נערה", "המאורסה", "והוזמו", "נהרגין", "ואין", "משלמין", "ממון", "בתו", "של", "פלוני", "והוזמו", "נהרגין", "ומשלמין", "ממון", "ממון", "לזה", "ונפשות", "לזה"]
def paragraph4 : List String := ["ואמר", "רבא", "פלוני", "רבע", "השור", "והוזמו", "נהרגין", "ואין", "משלמין", "ממון", "שורו", "של", "פלוני", "והוזמו", "נהרגין", "ומשלמין", "ממון", "ממון", "לזה", "ונפשות", "לזה"]

def words : List String := paragraph3 ++ paragraph4
abbrev penalties (death money : Bool) : Nat := (if death then 1 else 0) + (if money then 1 else 0)
abbrev owesMoney (harmedOthersProperty selfOnly : Bool) := harmedOthersProperty && !selfOnly

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 3 = ["רבא", "פלוני", "בא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 19).take 4 = ["ממון", "לזה", "ונפשות", "לזה"]) ∧
    (penalties true false = 1 ∧ penalties true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 33).take 7 = ["שורו", "של", "פלוני", "והוזמו", "נהרגין", "ומשלמין", "ממון"]) ∧
    (owesMoney true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RefutedWitnessesDeathAndMoney
