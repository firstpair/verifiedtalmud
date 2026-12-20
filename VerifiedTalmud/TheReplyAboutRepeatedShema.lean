import VerifiedTalmud.Catalog
/-! 33b:31. The speaker of the reply is supplied by the preceding dialogue. Within the discussion of repetition, the proposed recovery requires both a lapse and a subsequent change of attention. Take the response across the page break to demand attention from the outset. This stricter requirement fails exactly in the recovery case among recitations that eventually secure attention. The coercive language of the response supplies no additional rule here. -/
namespace Talmud.TheReplyAboutRepeatedShema
open Catalog

def words : List String := ["אמר", "ליה"]
def context33bp30 : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "ודילמא", "מעיקרא", "לא", "כוון", "דעתיה", "ולבסוף", "כוון", "דעתיה"]
def context34ap1 : List String := ["חברותא", "כלפי", "שמיא", "מי", "איכא", "אי", "לא", "כוון", "דעתיה", "מעיקרא", "מחינן", "ליה", "במרזפתא", "דנפחא", "עד", "דמכוין", "דעתיה:"]
def context33bp29 : List String := ["לא", "קשיא", "הא", "דאמר", "מילתא", "מילתא", "ותני", "לה", "והא", "דאמר", "פסוקא", "פסוקא", "ותני", "ליה"]


def recovery (first later : Bool) := !first && later
def addressed (first later : Bool) := first || recovery first later

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context33bp30.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((context33bp30.drop 4).take 1 = ["לאביי"]) else
  false

theorem objection (initial again : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (context33bp29.drop 2).take 6 = ["הא", "דאמר", "מילתא", "מילתא", "ותני", "לה"] ∧
     (words.drop 0).take 2 = ["אמר", "ליה"]) ∧
    ((addressed initial again ≠ initial ↔ recovery initial again = true)) := by
  refine ⟨by decide, ?_⟩
  cases initial <;> cases again <;> decide

theorem response (initial again : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     (context34ap1.drop 0).take 5 = ["חברותא", "כלפי", "שמיא", "מי", "איכא"] ∧
     (words.drop 0).take 2 = ["אמר", "ליה"]) ∧
    ((addressed initial again = true ∧ initial = false) ↔ recovery initial again = true) := by
  refine ⟨by decide, ?_⟩
  cases initial <;> cases again <;> decide

end Talmud.TheReplyAboutRepeatedShema
