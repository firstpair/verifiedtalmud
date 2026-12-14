import VerifiedTalmud.Catalog
/-! 113b:21. A Jew who testifies for a gentile in a gentile court against a fellow Jew without being asked. The flags mark being asked, a gentile court, and testimony against a Jew. Because the gentile courts extract money; the explanation continuing on the next page says on the word of one witness, while a Jewish court needs two. -/
namespace Talmud.TestifyingForTheGentileUnasked
open Catalog

def words : List String := ["מכריז", "רבא", "ואיתימא", "רב", "הונא", "דסלקין", "לעילא", "ודנחתין", "לתתא", "האי", "בר", "ישראל", "דידע", "סהדותא", "לכותי", "ולא", "תבעו", "מיניה", "ואזל", "ואסהיד", "ליה", "בדיני", "דכותי", "על", "ישראל", "חבריה", "משמתינן", "ליה", "מאי", "טעמא", "דאינהו", "מפקי", "ממונא"]

abbrev excommunicated (asked gentileCourt againstJew : Bool) : Bool := !asked && gentileCourt && againstJew
abbrev witnessesToExtract (gentileCourt : Bool) : Nat := if gentileCourt then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["מכריז", "רבא"]) else
  if p = «rav-huna» then decide ((words.drop 2).take 3 = ["ואיתימא", "רב", "הונא"]) else
  false

theorem textualCase (g j : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 15).take 6 = ["ולא", "תבעו", "מיניה", "ואזל", "ואסהיד", "ליה"]) ∧
    (excommunicated false true true = true ∧ excommunicated true g j = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases j <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 30).take 3 = ["דאינהו", "מפקי", "ממונא"]) ∧
    (witnessesToExtract true = 1 ∧ witnessesToExtract false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TestifyingForTheGentileUnasked
