import VerifiedTalmud.Catalog
/-! 32a:4–5. The first flag marks that the husband reached the agent or the wife before delivery, the second that he nullified the bill before a court elsewhere, the third that this happened after the enactment. Before it, a court elsewhere could void the bill; afterwards it cannot. The flags are as above. The mishna says he reached, not they reached: even meeting by chance lets him void the bill, and he is not presumed to mean only to pain her. -/
namespace Talmud.NullifyingThroughAnotherCourt
open Catalog

def paragraph4 : List String := ["בראשונה", "היה", "עושה", "ב\"ד", "ממקום", "אחר", "ומבטלו", "התקין", "רבן", "גמליאל", "הזקן", "שלא", "יהו", "עושין", "כן", "מפני", "תיקון", "העולם:"]
def paragraph5 : List String := ["גמ׳", "הגיעו", "לא", "קתני", "אלא", "הגיע", "ואפי'", "ממילא", "ולא", "אמרינן", "לצעורה", "הוא", "דקא", "מיכוין"]

def words : List String := paragraph4 ++ paragraph5
abbrev divorceStands (reached courtElsewhere afterEnactment : Bool) := !reached && (!courtElsewhere || afterEnactment)

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel-hazaken-(i)» then decide ((words.drop 8).take 3 = ["רבן", "גמליאל", "הזקן"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabban-gamliel-hazaken-(i)» = true ∧
     (words.drop 7).take 11 = ["התקין", "רבן", "גמליאל", "הזקן", "שלא", "יהו", "עושין", "כן", "מפני", "תיקון", "העולם:"]) ∧
    (divorceStands false true false = false ∧ divorceStands false true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (c a : Bool) :
    (inPassage «rabban-gamliel-hazaken-(i)» = true ∧
     (words.drop 19).take 5 = ["הגיעו", "לא", "קתני", "אלא", "הגיע"]) ∧
    (divorceStands true c a = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.NullifyingThroughAnotherCourt
