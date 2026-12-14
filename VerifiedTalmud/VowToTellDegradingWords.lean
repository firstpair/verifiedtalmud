import VerifiedTalmud.Catalog
/-! 72a:4. The flags mark the conditional vow and that the words are degrading. He must divorce her and pay her marriage contract. Rav Yehuda in the name of Shmuel: these are degrading matters. If they were not, she could comply and no divorce would be needed. -/
namespace Talmud.VowToTellDegradingWords
open Catalog

def words : List String := ["ואם", "אמר", "לה", "ע\"מ", "שתאמרי:", "ותימא", "אמר", "רב", "יהודה", "אמר", "שמואל", "דברים", "של", "קלון:"]

abbrev mustDivorce (conditionalVow degrading : Bool) : Bool := conditionalVow && degrading

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["ואם", "אמר", "לה"]) ∧
    (mustDivorce true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 4 = ["אמר", "שמואל", "דברים", "של"]) ∧
    (mustDivorce true false = false ∧ mustDivorce false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.VowToTellDegradingWords
