import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AttributionAndRank
open Catalog
set_option autoImplicit false

def reading (p : Person) (a r l : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((r → l) ∧ a)

def attribution24 : List String := ["ר'", "אליעזר", "אומר", "מורידין", "אותו", "מגדולתו", "שנאמר", "(במדבר", "לא,", "כא)", "ויאמר", "אלעזר", "הכהן", "אל", "אנשי", "הצבא", "וגו'", "אע\"ג", "דאמר", "להו", "לאחי", "אבא", "צוה", "ואותי", "לא", "צוה", "אפ\"ה", "איענש"]
def attribution25 : List String := ["דכתיב", "(במדבר", "כז,", "כא)", "ולפני", "אלעזר", "הכהן", "יעמד", "ולא", "אשכחן", "דאיצטריך", "ליה", "יהושע"]

def participant (p : Person) : Bool :=
  if p = «elazar» then decide ((attribution24.drop 11).take 2 = ["אלעזר", "הכהן"]) else
  if p = «joshua» then decide ((attribution25.drop 12).take 1 = ["יהושע"]) else
  false

theorem credit (a r l : Prop) (x : reading «rabbi-eliezer-b-hyrcanus» a r l) (h : r) : (participant «elazar» = true ∧
     participant «joshua» = true) ∧
    (l ∧ ¬(a → ¬l)) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

theorem direction (a : Prop) : (participant «elazar» = true ∧
     participant «joshua» = true) ∧
    ((reading «rabbi-eliezer-b-hyrcanus» a False True ∧ reading «rabbi-eliezer-b-hyrcanus» a False False) ↔ a) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

end Talmud.AttributionAndRank
