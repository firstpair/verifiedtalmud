import VerifiedTalmud.Catalog
/-! 39a:2–4. The first flag selects Rav Zevid’s view; false selects Rav Pappa’s, who reasons that the witnesses will tell others and word will reach the possessor. The flags record that keeping the matter is incumbent on the witness and that he promised silence. What is not incumbent on a person he says without noticing. -/
namespace Talmud.ProtestNotToBeRepeated
open Catalog

def paragraph2 : List String := ["אמר", "לא", "תימרו", "ליה", "מאי", "אמר", "רב", "זביד", "הא", "קאמר", "לא", "תימרו", "ליה", "רב", "פפא", "אמר", "לדידיה", "לא", "תימרו", "ליה", "לאחריני", "אימרו", "להו", "חברך", "חברא", "אית", "ליה", "חברא", "דחברך", "חברא", "אית", "ליה"]
def paragraph3 : List String := ["אמרו", "ליה", "לא", "אמרינן", "ליה", "אמר", "רב", "זביד", "הא", "קא", "אמרו", "ליה", "לא", "אמרינן", "ליה", "רב", "פפא", "אמר", "לדידיה", "לא", "אמרינן", "ליה", "לאחריני", "אמרי", "להו", "חברך", "חברא", "אית", "ליה", "וחברא", "דחברך", "חברא", "אית", "ליה"]
def paragraph4 : List String := ["אמר", "להו", "לא", "תיפוק", "לכו", "שותא", "אמר", "רב", "זביד", "הא", "קאמר", "לא", "תיפוק", "לכו", "שותא", "אמרו", "ליה", "לא", "מפקינן", "שותא", "אמר", "רב", "פפא", "הא", "קאמרי", "ליה", "לא", "מפקינן", "שותא", "רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "כל", "מילתא", "דלא", "רמיא", "עליה", "דאיניש", "אמר", "לה", "ולאו", "אדעתיה:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev protestValid (zevidView saidDoNotTellHim : Bool) := !(zevidView && saidDoNotTellHim)
abbrev wordSpreads (incumbentOnHim promisedSilence : Bool) := !incumbentOnHim || !promisedSilence

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 6).take 2 = ["רב", "זביד"]) else
  if p = «rav-pappa» then decide ((words.drop 13).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 95).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 23).take 9 = ["חברך", "חברא", "אית", "ליה", "חברא", "דחברך", "חברא", "אית", "ליה"]) ∧
    (protestValid false s = true ∧ (protestValid true s = true ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 101).take 9 = ["כל", "מילתא", "דלא", "רמיא", "עליה", "דאיניש", "אמר", "לה", "ולאו"]) ∧
    (wordSpreads false p = true ∧ (wordSpreads true p = true ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ProtestNotToBeRepeated
