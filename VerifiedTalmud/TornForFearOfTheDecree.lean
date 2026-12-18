import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 64a:10–11. The flags mark witnesses to the delivery and witnesses to the signatures. Rabba ascribes the mishna to the view that delivery witnesses effect the divorce. Plain Rabba is entered as rabbah-b-nachmani by convention. The flags mark a time of persecution and that the bill was received. Rav Yehuda, in Rav’s name, reports that the mishna was taught in a time of decree, when the bill had to be destroyed. -/
namespace Talmud.TornForFearOfTheDecree
open Catalog

def paragraph10 : List String := ["תינח", "אמרה", "קיבל", "למה", "לי", "אמר", "רבה", "הא", "מני", "ר\"א", "היא", "דאמר", "עדי", "מסירה", "כרתי"]
def paragraph11 : List String := ["קרע", "למה", "לי", "אמר", "רב", "יהודה", "א\"ר", "בשעת", "הגזירה", "שנו"]

def words : List String := paragraph10 ++ paragraph11
abbrev divorceTakes (deliveryWitnesses signatureWitnesses : Bool) : Bool := deliveryWitnesses && (signatureWitnesses || !signatureWitnesses)
abbrev mustTear (persecution received : Bool) : Bool := persecution && received

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 6).take 1 = ["רבה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 20).take 1 = ["יהודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((paragraph10.drop 9).take 1 = ["ר\"א"]) else
  if p = «rav» then decide ((paragraph11.drop 6).take 1 = ["א\"ר"]) else
  false

theorem textualCase (d s : Bool) :
    (participant «rabbi-elazar-b-shamua» = true ∧
     participant «rav» = true) ∧
    ((inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 12).take 3 = ["עדי", "מסירה", "כרתי"]) ∧
    (divorceTakes d s = true ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

theorem consequence (r : Bool) :
    (participant «rabbi-elazar-b-shamua» = true ∧
     participant «rav» = true) ∧
    ((inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 22).take 3 = ["בשעת", "הגזירה", "שנו"]) ∧
    (mustTear false r = false ∧ mustTear true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TornForFearOfTheDecree
