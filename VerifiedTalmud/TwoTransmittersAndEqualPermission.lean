import VerifiedTalmud.Catalog
/-! 48a:19. The alternative attribution is retained without choosing between Rava and Rav Pappa. The rule immediately following on 48b distinguishes direct injury from stumbling both when both parties have permission and when neither does. Only equal-status cases are tested. -/
namespace Talmud.TwoTransmittersAndEqualPermission
open Catalog

def words : List String := ["ואזדו", "לטעמייהו", "דאמר", "רבא", "ואיתימא", "רב", "פפא"]

abbrev reporter136 (variant : Bool) := if variant then «rav-pappa» else «rava»
abbrev joint136 (one two direct : Bool) := (one == two) && direct

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 5).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 2).take 5 = ["דאמר", "רבא", "ואיתימא", "רב", "פפא"]) ∧
    (reporter136 v = «rav-pappa» ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (p d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 2 = ["ואזדו", "לטעמייהו"]) ∧
    (joint136 p p d = d) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.TwoTransmittersAndEqualPermission
