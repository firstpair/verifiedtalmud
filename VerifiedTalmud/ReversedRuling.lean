import VerifiedTalmud.Catalog
/-! Rosh Hashanah 22a:2–7. DISPUTE: Rav Hanan reports the
same named ruling while teaching the attributions in reverse.
MODEL: two positions on the pair of relatives, two assignment orders.
Silence is not encoded as assent. -/
namespace Talmud.ReversedRuling
open Catalog

inductive Edition | usual | inverted deriving DecidableEq

def combine (v : Edition) (p : Person) :=
  (v=.usual ∧ p=«shimon-bar-yochai») ∨ (v=.inverted ∧ p=«rabbi-yose-b-chalafta»)

def report (a b c p : Person) :=
  a=«tavi-son-of-mari-tavi» ∧ b=«mar-ukva» ∧ c=«shmuel-(amora)» ∧ p=«shimon-bar-yochai»

theorem opposite (p : Person) (h : p=«shimon-bar-yochai» ∨ p=«rabbi-yose-b-chalafta») :
    combine .usual p ↔ ¬combine .inverted p := by
  rcases h with rfl|rfl <;> unfold combine <;> decide

theorem swap (v : Edition) :
    combine v «shimon-bar-yochai» ↔ ¬combine v «rabbi-yose-b-chalafta» := by
  cases v <;> unfold combine <;> decide

theorem transmission (p : Person) (h : report «tavi-son-of-mari-tavi» «mar-ukva» «shmuel-(amora)» p) (v : Edition) :
    combine v p ↔ v=.usual := by
  rw [h.2.2.2]
  cases v <;> unfold combine <;> decide

def teaches (a p : Person) (v : Edition) :=
  a=«rav-hanan-b-rabbah» ∧ p=«shimon-bar-yochai» ∧ v=.inverted

theorem sameName (p : Person) (v : Edition) (h : teaches «rav-hanan-b-rabbah» p v)
    (r : report «tavi-son-of-mari-tavi» «mar-ukva» «shmuel-(amora)» p) :
    ¬combine v p ∧ combine .usual p := by
  simp only [transmission p r,h.2.2]
  decide

end Talmud.ReversedRuling
