import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DurationAndStatus
open Catalog

/- SOURCE: Niddah 38a:2–4.
MODELING: Test Levi’s reply to Meir’s examples of forty or fifty days. Partition those days according to the two classes in the argument. These are textual classifications only. -/

def duration (p : Person) (days : Nat) := p=«rabbi-meir» ∧ (days=40 ∨ days=50)

def reply (days : Nat) (niddah : Nat) (ziva : Nat) (pure : Nat) := days=niddah+ziva ∧ pure=ziva

def attribution3 : List String := ["בשלמא", "לרב", "משכחת", "לה", "כרב", "אדא", "בר", "אהבה", "אלא", "ללוי", "קשיא"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution3.drop 0).take 2 = ["בשלמא", "לרב"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution3.drop 4).take 4 = ["כרב", "אדא", "בר", "אהבה"]) else
  if p = «rabbi-levi» then decide ((attribution3.drop 9).take 1 = ["ללוי"]) else
  false

theorem totalPurity (days : Nat) (niddah : Nat) (ziva : Nat) (pure : Nat) : (participant «rav» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «rabbi-levi» = true) ∧
    (duration «rabbi-meir» days → reply days niddah ziva pure → (pure=days ↔ niddah=0)) := by
  refine ⟨by decide, ?_⟩
  unfold duration reply at *
  grind

theorem sameCount (pure : Nat) (a b : Nat) : (participant «rav» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «rabbi-levi» = true) ∧
    (reply 40 a pure pure → reply 50 b pure pure → b=a+10) := by
  refine ⟨by decide, ?_⟩
  unfold reply at *
  grind

end Talmud.DurationAndStatus
