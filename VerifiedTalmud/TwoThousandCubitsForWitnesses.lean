import VerifiedTalmud.Catalog
/-! 23b:7–8. Before the ordinance they did not move from the courtyard all day; Rabban Gamliel the Elder ordained that they may walk two thousand cubits in every direction. The first flag marks a midwife or one who came to rescue from fire, troops, a river or a collapse, the second a witness. They too have two thousand cubits like the people of the town. -/
namespace Talmud.TwoThousandCubitsForWitnesses
open Catalog

def paragraph7 : List String := ["בראשונה", "לא", "היו", "זזין", "משם", "כל", "היום", "התקין", "רבן", "גמליאל", "הזקן", "שיהו", "מהלכין", "אלפים", "אמה", "לכל", "רוח"]
def paragraph8 : List String := ["ולא", "אלו", "בלבד", "אלא", "אף", "חכמה", "הבאה", "ליילד", "והבא", "להציל", "מן", "הדליקה", "ומן", "הגייס", "ומן", "הנהר", "ומן", "המפולת", "הרי", "אלו", "כאנשי", "העיר", "ויש", "להם", "אלפים", "לכל", "רוח:"]

def words : List String := paragraph7 ++ paragraph8
abbrev walkLimit (afterOrdinance : Bool) : Nat := if afterOrdinance then 2000 else 0
abbrev likeTownsman (cameToRescue cameToTestify : Bool) : Bool := cameToRescue || cameToTestify

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel-hazaken-(i)» then decide ((words.drop 7).take 4 = ["התקין", "רבן", "גמליאל", "הזקן"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel-hazaken-(i)» = true ∧
     (words.drop 11).take 6 = ["שיהו", "מהלכין", "אלפים", "אמה", "לכל", "רוח"]) ∧
    (walkLimit false = 0 ∧ walkLimit true = 2000) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabban-gamliel-hazaken-(i)» = true ∧
     (words.drop 35).take 4 = ["הרי", "אלו", "כאנשי", "העיר"]) ∧
    (likeTownsman true t = true ∧ likeTownsman false false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoThousandCubitsForWitnesses
