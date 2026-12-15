import VerifiedTalmud.Catalog
/-! 100a:4. Treat the attached opening parenthesis as part of the first token and exclude the label for the mnemonic. Preserve the transmitted order without deciding which statement supplies the desired proof. -/
namespace Talmud.FourMnemonicLettersForMeirsStatements
open Catalog

def words : List String := ["הי", "רבי", "מאיר", "אילימא", "רבי", "מאיר", "(ד'", "ל'", "מ'", "פ'", "סימן)"]

abbrev cues := (words.drop 6).take 4
abbrev authority := «rabbi-meir»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 6 = ["הי", "רבי", "מאיר", "אילימא", "רבי", "מאיר"] ∧
     (words.drop 6).take 5 = ["(ד'", "ל'", "מ'", "פ'", "סימן)"]) ∧
    (authority = «rabbi-meir» ∧ cues.length = 4 ∧ cues.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 5 = ["(ד'", "ל'", "מ'", "פ'", "סימן)"]) ∧
    (cues = ["(ד'","ל'","מ'","פ'"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourMnemonicLettersForMeirsStatements
