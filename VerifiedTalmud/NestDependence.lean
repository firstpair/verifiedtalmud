import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NestDependence
open Catalog
set_option autoImplicit false

/-! An inference about broken branches needs both an attribution
of the material and identification of the object taken. -/
structure Reading where
  localBranches : Prop
  nestItself : Prop

def offered (p : Person) (r : Reading) :=
  (p = «rabbi-shimon-b-lakish» ∧ r.localBranches ∧ r.nestItself) ∨
  (p = «rabbi-yochanan-b-napacha» ∧ ¬r.localBranches ∧ ¬r.nestItself)

def informative (r : Reading) :=
  ∀ permitted : Prop, (r.localBranches → r.nestItself → permitted) → permitted

def attribution3 : List String := ["איתיביה", "ריש", "לקיש", "לרבי", "יוחנן", "הקן", "שבראש", "האילן", "של", "הקדש", "אין", "נהנין", "ואין", "מועלין", "שבאשירה", "יתיז", "בקנה"]
def attribution8 : List String := ["אמר", "רבי", "אבהו", "א\"ר", "יוחנן", "לעולם", "דאייתי", "מעלמא", "ומאי", "יתיז", "יתיז", "אפרוחים"]
def attribution9 : List String := ["אמר", "ליה", "רבי", "יעקב", "לרבי", "ירמיה", "אפרוחים", "כאן", "וכאן", "מותרין", "ביצים", "כאן", "וכאן", "אסורין", "אמר", "רב", "אשי", "אם", "אפרוחים", "צריכין", "לאמן", "כביצים", "דמו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((attribution3.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution3.drop 3).take 2 = ["לרבי", "יוחנן"]) else
  if p = «rabbi-abahu» then decide ((attribution8.drop 1).take 2 = ["רבי", "אבהו"]) else
  if p = «rabbi-yaakov-meilah-14a» then decide ((attribution9.drop 2).take 2 = ["רבי", "יעקב"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution9.drop 4).take 2 = ["לרבי", "ירמיה"]) else
  if p = «rav-ashi» then decide ((attribution9.drop 15).take 2 = ["רב", "אשי"]) else
  false

theorem both_required (r : Reading) :
    (participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-abahu» = true) ∧
    (informative r ↔ r.localBranches ∧ r.nestItself) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    exact h _ (fun a b => And.intro a b)
  · rintro ⟨a,b⟩ _ k
    exact k a b

theorem separates (p : Person) (r : Reading) (k : offered p r) :
    (participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-abahu» = true) ∧
    (informative r ↔ p = «rabbi-shimon-b-lakish») := by
  refine ⟨by decide, ?_⟩
  rw [(both_required r).2]
  have : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold offered at k
  grind

theorem response (r : Reading) (k : offered «rabbi-yochanan-b-napacha» r) :
    (participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-abahu» = true) ∧
    (¬informative { r with localBranches := True } ∧
      ¬informative { r with nestItself := True }) := by
  refine ⟨by decide, ?_⟩
  simp [offered,show «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» by decide] at k
  simp [show ∀ z : Reading, informative z ↔ z.localBranches ∧ z.nestItself from fun z => (both_required z).2,k.1,k.2]

inductive Occupant where | egg | dependent | independent
def permitted : Occupant → Prop
  | .independent => True
  | _ => False
def hatched : Occupant → Prop
  | .egg => False
  | _ => True

theorem hatching_insufficient :
    (participant «rabbi-yaakov-meilah-14a» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rav-ashi» = true) ∧
    (¬∃ rule : Prop → Prop, ∀ c, rule (hatched c) ↔ permitted c) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩
  exact (h .dependent).mp ((h .independent).mpr trivial)

end Talmud.NestDependence
