import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FlowBoundary
open Catalog

/- SOURCE: Sanhedrin 87b:5–6.
MODELING: At the transition into the pure interval compare Rav's statutory change with the cessation condition in the two-source reading. This is ritual classification only. -/

def singleSource (p : Person) (newPeriod : Prop) := p=rav ∧ newPeriod

def dual (newPeriod : Prop) (ceased : Prop) := newPeriod ∧ ceased

def attribution5 : List String := ["דם", "לידה", "בפלוגתא", "דרב", "ולוי", "דאתמר", "רב", "אמר", "מעין", "אחד", "הוא", "התורה", "טימאתו", "והתורה", "טיהרתו"]

def participant (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((attribution5.drop 4).take 2 = ["ולוי", "דאתמר"]) else
  false

theorem continuousCase (newPeriod : Prop) (ceased : Prop) : (participant «levi-b-sisi» = true) ∧
    (singleSource rav newPeriod ∧ ¬dual newPeriod ceased ↔ newPeriod ∧ ¬ceased) := by
  refine ⟨by decide, ?_⟩
  unfold singleSource dual at *
  grind

theorem valueOfCessation (newPeriod : Prop) : (participant «levi-b-sisi» = true) ∧
    (singleSource rav newPeriod ↔ ¬(dual newPeriod False ↔ dual newPeriod True)) := by
  refine ⟨by decide, ?_⟩
  unfold singleSource dual at *
  grind

end Talmud.FlowBoundary
