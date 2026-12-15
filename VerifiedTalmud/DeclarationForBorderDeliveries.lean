import VerifiedTalmud.Catalog
/-! 2a:1–2. Record witnessing the writing and signing separately. Use ludRoute for the route from Kefar Ludim to Lod. Membership denotes explicit inclusion in the cumulative list. -/
namespace Talmud.DeclarationForBorderDeliveries
open Catalog

def paragraph1 : List String := ["מתני׳", "המביא", "גט", "ממדינת", "הים", "צריך", "שיאמר", "בפני", "נכתב", "ובפני", "נחתם"]
def paragraph2 : List String := ["רבן", "גמליאל", "אומר", "אף", "המביא", "מן", "הרקם", "ומן", "החגר", "ר'", "אליעזר", "אומר", "אפילו", "מכפר", "לודים", "ללוד"]

def words : List String := paragraph1 ++ paragraph2
abbrev completeDeclaration (written signed : Bool) := written && signed
inductive Route where | overseas | rekem | heger | ludRoute deriving DecidableEq
open Route
abbrev gamlielList := [overseas,rekem,heger]
abbrev extendedList := gamlielList ++ [ludRoute]

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 11).take 2 = ["רבן", "גמליאל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 20).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 10 = ["המביא", "גט", "ממדינת", "הים", "צריך", "שיאמר", "בפני", "נכתב", "ובפני", "נחתם"]) ∧
    (completeDeclaration w s = true ↔ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 9 = ["רבן", "גמליאל", "אומר", "אף", "המביא", "מן", "הרקם", "ומן", "החגר"] ∧
     (words.drop 20).take 7 = ["ר'", "אליעזר", "אומר", "אפילו", "מכפר", "לודים", "ללוד"]) ∧
    (rekem ∈ gamlielList ∧ heger ∈ gamlielList ∧ ludRoute ∉ gamlielList ∧ ludRoute ∈ extendedList) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeclarationForBorderDeliveries
