import VerifiedTalmud.Catalog

namespace Talmud.AddedMonth
open Catalog

/- SOURCE: Jerusalem Shekalim 1:2:3–4.
MODELING: Treat the quoted earlier rule conditionally. The added
month illustrates an exemption in the sabbatical year itself. The
year afterward has a different rationale. The passage also reports
qualifications concerning imports and irregular years. -/

inductive Year where | seventh | following | other deriving DecidableEq

def discouraged (y : Year) := y ≠ .other
def effective (done : Prop) := done
def titheCase (reader : Person) (y : Year) (done : Prop) :=
  reader = «rebbi-jonathan-b-rebbi-isaac-b-aha» ∧ y = .seventh ∧ effective done

theorem remaining (y : Year) (d : Prop) :
    (discouraged y ∧ effective d ∧ ¬ titheCase «rebbi-jonathan-b-rebbi-isaac-b-aha» y d) ↔
      y = .following ∧ d := by
  cases y <;> simp [discouraged,effective,titheCase]

theorem noSingleFlag :
    ¬ ∃ f : Prop → Prop, ∀ y, f (discouraged y) ↔
      titheCase «rebbi-jonathan-b-rebbi-isaac-b-aha» y True := by
  rintro ⟨_,h⟩
  have a := h .seventh
  have b := h .following
  simp [discouraged,titheCase,effective] at a b
  exact b a

def grainReason (speaker : Person) (y : Year) :=
  speaker = «rabbi-abun-jerusalem» ∧ y = .following

theorem distinguishReasons (y : Year) :
    (titheCase «rebbi-jonathan-b-rebbi-isaac-b-aha» y True ∨
      grainReason «rabbi-abun-jerusalem» y) ↔ discouraged y := by
  cases y <;> simp [titheCase,effective,grainReason,discouraged]

def reported (house : Person) (y : Year) :=
  house = «rabban-gamliel» ∧ y = .following

theorem noPermissionInference (y : Year) (e : reported «rabban-gamliel» y) :
    discouraged y ∧ effective True ∧ ¬ titheCase «rebbi-jonathan-b-rebbi-isaac-b-aha» y True := by
  exact (remaining y True).mpr ⟨e.2,trivial⟩

def afterChange (reporter teacher : Person) (imports : Prop) (y : Year) :=
  reporter = «rav-zera» ∧ teacher = «rabbi-abahu» ∧
    discouraged y ∧ ¬ (imports ∧ y = .seventh)

theorem changedScope (y : Year) (imports : Prop) :
    (discouraged y ∧ ¬ afterChange «rav-zera» «rabbi-abahu» imports y) ↔
      imports ∧ y = .seventh := by
  cases y <;> simp [discouraged,afterChange]

end Talmud.AddedMonth
