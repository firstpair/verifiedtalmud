import VerifiedTalmud.Catalog
/-! 24a:4. Read the Sages’ additional sites as an extension of Rabbi Yehuda’s examples. The bird in the cabinet and the deer in the house are exactly the shared positive cases in this model. For the deer, and only for the deer, the garden, courtyard and enclosure separate the two lists. The Gemara explicitly contrasts house and enclosure. -/
namespace Talmud.YehudaAndTheDeerEnclosure
open Catalog

def words : List String := ["דתנן", "ר'", "יהודה", "אומר", "הצד", "צפור", "למגדל", "וצבי", "לבית", "חייב", "לבית", "הוא", "דמחייב", "אבל", "לביברין", "לא", "וחכמים", "אומרים", "צפור", "למגדל", "וצבי", "לגנה", "ולחצר", "ולביברין"]

inductive Site where
 | cabinet | house | garden | yard | enclosure
 deriving DecidableEq
def trap (sages bird : Bool) (s : Site) :=
  if bird then s = .cabinet else s = .house ∨ (sages = true ∧ (s = .garden ∨ s = .yard ∨ s = .enclosure))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  false

theorem textualCase (b : Bool) (s : Site) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 5 = ["צפור", "למגדל", "וצבי", "לבית", "חייב"] ∧
     (words.drop 16).take 8 = ["וחכמים", "אומרים", "צפור", "למגדל", "וצבי", "לגנה", "ולחצר", "ולביברין"]) ∧
    ((trap true b s ∧ trap false b s) ↔ (b = true ∧ s = .cabinet) ∨ (b = false ∧ s = .house)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> unfold trap <;> decide

theorem consequence (b : Bool) (s : Site) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 6 = ["לבית", "הוא", "דמחייב", "אבל", "לביברין", "לא"] ∧
     (words.drop 20).take 4 = ["וצבי", "לגנה", "ולחצר", "ולביברין"]) ∧
    ((trap true b s ∧ ¬ trap false b s) ↔ b = false ∧ (s = .garden ∨ s = .yard ∨ s = .enclosure)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> unfold trap <;> decide

end Talmud.YehudaAndTheDeerEnclosure
