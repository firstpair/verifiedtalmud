import VerifiedTalmud.Catalog
/-! 68a:10–11. The first flag marks a man unfit for her, the second intercourse. Rav reads “to a stranger” (Leviticus 22:12): once she had intercourse with one unfit for her, he disqualified her. Rav Yehuda reports in the name of Rav. The Gemara objects that the verse may only teach that a priest’s daughter married to a non-priest does not eat; marriage to a stranger is the case that disqualifies. -/
namespace Talmud.PriestsDaughterAndTheStranger
open Catalog

def paragraph10 : List String := ["מנא", "הני", "מילי", "אמר", "רב", "יהודה", "אמר", "רב", "אמר", "קרא", "(ויקרא", "כב,", "יב)", "ובת", "כהן", "כי", "תהיה", "לאיש", "זר", "כיון", "שנבעלה", "לפסול", "לה", "פסלה"]
def paragraph11 : List String := ["האי", "מיבעי", "ליה", "דקאמר", "רחמנא", "בת", "כהן", "דמינסבא", "לזר", "לא", "תיכול"]

def words : List String := paragraph10 ++ paragraph11
abbrev disqualified (unfitPartner intercourse : Bool) : Bool := unfitPartner && intercourse
abbrev citedFrom (p : Person) : Option Person := if p = «rav-yehudah-b-yechezkel» then some «rav» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (u i : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 19).take 5 = ["כיון", "שנבעלה", "לפסול", "לה", "פסלה"]) ∧
    (disqualified u i = true ↔ (u = true ∧ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases i <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 29).take 6 = ["בת", "כהן", "דמינסבא", "לזר", "לא", "תיכול"]) ∧
    (citedFrom «rav-yehudah-b-yechezkel» = some «rav» ∧ disqualified true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestsDaughterAndTheStranger
