import VerifiedTalmud.Catalog
/-! 16b:6. The two four-word clauses agree in the command and the last two words. Only the noun in the second position changes. The clauses share the four words asking whether anyone in this generation qualifies. Their two-word conclusions differ, distinguishing receiving a rebuke from knowing how to give it. -/
namespace Talmud.TarfonAndTheReturningRebuke
open Catalog

def words : List String := ["תניא", "א\"ר", "טרפון", "(תמיהני)", "אני", "אם", "יש", "בדור", "הזה", "שמקבל", "תוכחה", "אם", "אמר", "לו", "טול", "קיסם", "מבין", "עיניך", "אמר", "לו", "טול", "קורה", "מבין", "עיניך", "אמר", "רבי", "אלעזר", "בן", "עזריה", "תמיהני", "אם", "יש", "בדור", "הזה", "שיודע", "להוכיח"]

def firstLine := (words.drop 14).take 4
def replyLine := (words.drop 20).take 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 2).take 1 = ["טרפון"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 26).take 3 = ["אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 14).take 4 = ["טול", "קיסם", "מבין", "עיניך"] ∧
     (words.drop 20).take 4 = ["טול", "קורה", "מבין", "עיניך"]) ∧
    (firstLine.length = 4 ∧ replyLine.length = 4 ∧ firstLine.head? = replyLine.head? ∧ firstLine[1]? ≠ replyLine[1]? ∧ firstLine.drop 2 = replyLine.drop 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 9).take 2 = ["שמקבל", "תוכחה"] ∧
     (words.drop 34).take 2 = ["שיודע", "להוכיח"]) ∧
    (let a := (words.drop 5).take 6; let b := (words.drop 30).take 6; a.take 4 = b.take 4 ∧ a.drop 4 ≠ b.drop 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TarfonAndTheReturningRebuke
