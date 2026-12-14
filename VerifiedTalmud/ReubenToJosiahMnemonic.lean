import VerifiedTalmud.Catalog
/-! 55b:11. Four individuals (Reuben, David, Solomon and the king written ויואש) and two households (the sons of Eli and the sons of Samuel): six subjects. The Hebrew of the mnemonic reads ויואש; the English, following the statements that come later, renders it Josiah, so that king is left unnamed. “The sons of Eli” and “the sons of Samuel” name groups through their fathers; the prophet Samuel and Eli are therefore named, though the statements concern their sons. -/
namespace Talmud.ReubenToJosiahMnemonic
open Catalog

def words : List String := ["ראובן", "בני", "עלי", "בני", "שמואל", "דוד", "ושלמה", "ויואש", "סימן:"]

abbrev mnemonicItems (individuals households : Nat) : Nat := individuals + households

def inPassage (p : Person) : Bool :=
  if p = «reuben» then decide ((words.drop 0).take 1 = ["ראובן"]) else
  if p = «eli» then decide ((words.drop 2).take 1 = ["עלי"]) else
  if p = «samuel-(prophet)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «king-david» then decide ((words.drop 5).take 1 = ["דוד"]) else
  if p = «king-solomon» then decide ((words.drop 6).take 1 = ["ושלמה"]) else
  false

theorem textualCase  :
    (inPassage «reuben» = true ∧
     inPassage «eli» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 0).take 9 = ["ראובן", "בני", "עלי", "בני", "שמואל", "דוד", "ושלמה", "ויואש", "סימן:"]) ∧
    (mnemonicItems 4 2 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «reuben» = true ∧
     inPassage «eli» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 1).take 4 = ["בני", "עלי", "בני", "שמואל"]) ∧
    (mnemonicItems 0 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReubenToJosiahMnemonic
