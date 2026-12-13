import VerifiedTalmud.Catalog

namespace Talmud.VowCapacity
open Catalog
set_option autoImplicit false

/-! Niddah 46b:14–19 and 47a:1–8. The repeated argument
tests a mismatch of legal levels. The two sources of authority
are Torah law (true) and rabbinic law (false). Passing this
necessary test alone does not establish validity. -/

def sufficientLevel (agent duty : Prop) := duty → agent

inductive View where | strict | discerning

def author : View → Person
  | .strict => «rabbi-yehudah-b-ilai»
  | .discerning => «rabbi-yose-b-chalafta»

def valid (v : View) (reached : Prop) := v = .discerning ∧ reached

def compatible (v : View) (reached vows teruma : Prop) :=
  valid v reached → sufficientLevel vows teruma

theorem inference (v : View) (reached teruma : Prop) :
    (∀ vows, compatible v reached vows teruma → vows) ↔
    author v = «rabbi-yose-b-chalafta» ∧ reached ∧ teruma := by
  constructor
  · intro h
    have k := h False
    cases v <;> simp [compatible,valid,sufficientLevel,author] at *
    all_goals grind
  · intro h vows possible
    cases v <;>
      simp [compatible,valid,sufficientLevel,author,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»] at *
    grind

theorem no_transfer (v : View) (h : author v = «rabbi-yose-b-chalafta») :
    compatible v True False False ∧ ¬ compatible v True False True := by
  cases v <;>
    simp [compatible,valid,sufficientLevel,author,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»] at *

/-- A person may transmit a tradition without accepting it.
Even grant that endorsement would establish the higher obligation. -/
theorem transmission (teaches accepts : Person → Prop)
    (t : teaches «rabbi-yose-b-chalafta»)
    (a : ¬ accepts «rabbi-yose-b-chalafta») :
    ¬ (∀ teruma : Prop, (accepts «rabbi-yose-b-chalafta» → teruma) →
      teaches «rabbi-yose-b-chalafta» → teruma) := by
  exact fun h => h False a t

theorem mixture_argument (challah teruma : Prop)
    (link : teruma → challah) (exempt : sufficientLevel False challah) :
    ¬ teruma := by
  exact fun t => exempt (link t)

theorem partial_return (allReturnedWith : Person → Prop)
    (few : ¬ allReturnedWith «ezra») :
    ∃ challah teruma : Prop, (challah → allReturnedWith «ezra») ∧
      sufficientLevel False challah ∧ teruma ∧ ¬ (teruma → challah) := by
  exact ⟨allReturnedWith «ezra»,True,id,few,trivial,fun h => few (h trivial)⟩

theorem combined_evidence (v : View) (h : author v = «rabbi-yose-b-chalafta»)
    (vows teruma : Prop) :
    (∃ challah, compatible v True vows teruma ∧ sufficientLevel False challah ∧
      ¬ (teruma → challah)) ↔ teruma ∧ vows := by
  cases v <;>
    simp [compatible,valid,sufficientLevel,author,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»] at *
  constructor
  · rintro ⟨_,hv,hc,ht⟩
    grind
  · rintro ⟨ht,hv⟩
    exact ⟨fun _ => hv,False,by simp [ht]⟩

end Talmud.VowCapacity
