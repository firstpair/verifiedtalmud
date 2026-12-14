import VerifiedTalmud.Catalog
/-! 3a:8–10. A sin offering slaughtered for a burnt offering is unfit; for non-sacred meat, fit. Only intent of its own kind ruins it. The flags mark intent of its kind and an explicit intent. Remove the gentile intent from a bill and it is unspecified, and an unspecified bill is invalid; remove the non-sacred intent from an offering and it is unspecified, and unspecified offerings are fit. -/
namespace Talmud.NonSacredIntentDoesNotRuin
open Catalog

def paragraph8 : List String := ["תו", "רמי", "מילתא", "אחריתי", "מי", "אמר", "רב", "יהודה", "אמר", "רב", "חטאת", "ששחטה", "לשם", "עולה", "פסולה", "שחטה", "לשם", "חולין", "כשירה", "אלמא", "דמינה", "מחריב", "בה", "דלאו", "מינה", "לא", "מחריב", "בה"]
def paragraph9 : List String := ["ורמינהי", "כל", "הגט", "שנכתב", "שלא", "לשם", "אשה", "פסול", "ואפי'", "לשם", "גויה", "נמי", "פסול"]
def paragraph10 : List String := ["ושני", "גט", "דל", "גויה", "מיניה", "הוה", "ליה", "סתמא", "וסתמא", "פסול", "קדשים", "דל", "חולין", "מינייהו", "הוה", "ליה", "סתמא", "וסתמא", "כשירים"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev fit (ofItsKind specified : Bool) := !(ofItsKind && specified)
abbrev getValid (specifiedWoman : Bool) := specifiedWoman

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 8).take 3 = ["אמר", "רב", "חטאת"]) else
  false

theorem textualCase (k s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 5 = ["חטאת", "ששחטה", "לשם", "עולה", "פסולה"]) ∧
    (fit k s = false ↔ k = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 49).take 11 = ["וסתמא", "פסול", "קדשים", "דל", "חולין", "מינייהו", "הוה", "ליה", "סתמא", "וסתמא", "כשירים"]) ∧
    (getValid false = false ∧ fit false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NonSacredIntentDoesNotRuin
