import VerifiedTalmud.Catalog
/-! 76a:1. The first flag says the item is not normally fit to store, the second that its owner stored it. Once one stored it, another who carries it out is liable by the first one’s intention. Rabbi Shimon ben Elazar states it as a principle; it applies even to an item that people do not usually store. -/
namespace Talmud.StoredByOneCarriedByAnother
open Catalog

def words : List String := ["א\"ר", "אלעזר", "הא", "דלא", "כר\"ש", "בן", "אלעזר", "דתניא", "כלל", "אמר", "ר'", "שמעון", "בן", "אלעזר", "כל", "שאינו", "כשר", "להצניע", "ואין", "מצניעין", "כמוהו", "והוכשר", "לזה", "והצניעו", "ובא", "אחר", "והוציאו", "נתחייב", "זה", "במחשבה", "של", "זה:"]

abbrev liable (unfitToStore storedByOwner : Bool) : Bool := storedByOwner
abbrev principleBy : Person := «rabbi-shimon-b-elazar»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 11).take 4 = ["שמעון", "בן", "אלעזר", "כל"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 27).take 4 = ["נתחייב", "זה", "במחשבה", "של"]) ∧
    (liable u true = true ∧ liable u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 8).take 2 = ["כלל", "אמר"]) ∧
    (principleBy = «rabbi-shimon-b-elazar» ∧ liable true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StoredByOneCarriedByAnother
