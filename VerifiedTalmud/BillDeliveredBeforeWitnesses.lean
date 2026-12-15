import VerifiedTalmud.Catalog
/-! 86a:5–6. The flags mark signatures of witnesses, delivery before witnesses and Rabbi Eliezer’s view. Written in his own hand without witnesses, it is one of the three unfit bills, though a child of a later marriage is legitimate. Rabbi Eliezer: even without signatures, if it was given to her before witnesses it is valid, since witnesses sign only for the general good; without delivery before witnesses it is not. -/
namespace Talmud.BillDeliveredBeforeWitnesses
open Catalog

def paragraph5 : List String := ["כתב", "בכתב", "ידו", "ואין", "עליו", "עדים", "יש", "עליו", "עדים", "ואין", "בו", "זמן", "יש", "בו", "זמן", "ואין", "בו", "אלא", "עד", "אחד", "הרי", "אלו", "שלשה", "גיטין", "פסולין", "ואם", "נשאת", "הולד", "כשר"]
def paragraph6 : List String := ["רבי", "אליעזר", "אומר", "אע\"פ", "שאין", "עליו", "עדים", "אלא", "שנתנו", "לה", "בפני", "עדים", "כשר", "וגובה", "מנכסים", "משועבדים", "שאין", "העדים", "חותמים", "על", "הגט", "אלא", "מפני", "תיקון", "העולם:"]

def words : List String := paragraph5 ++ paragraph6
abbrev billValid (signedByWitnesses deliveredBeforeWitnesses eliezerView : Bool) : Bool := signedByWitnesses || (eliezerView && deliveredBeforeWitnesses)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 29).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (d e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 9 = ["הרי", "אלו", "שלשה", "גיטין", "פסולין", "ואם", "נשאת", "הולד", "כשר"]) ∧
    (billValid false d false = false ∧ billValid true d e = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 36).take 6 = ["אלא", "שנתנו", "לה", "בפני", "עדים", "כשר"]) ∧
    (billValid false true true = true ∧ billValid false false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BillDeliveredBeforeWitnesses
