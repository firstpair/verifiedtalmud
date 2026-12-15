import VerifiedTalmud.Catalog
/-! 79b:6. Use the woman’s denial that her father could act for her as the distinguishing fact. In its absence the aligned explanation leaves the betrothal uncertain. Track only the uncertainty identified in this case. The denial branch records her challenge without independently adjudicating it. -/
namespace Talmud.TwoReportsUnderShmuel
open Catalog

def words : List String := ["לא", "אידי", "ואידי", "כשמואל", "כאן", "במכחשתו", "כאן", "בשאין", "מכחשתו"]

inductive Status where | disputedAuthority | uncertain deriving DecidableEq
abbrev report (denies : Bool) := if denies then Status.disputedAuthority else Status.uncertain

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["כשמואל"]) else
  false

theorem textualCase (x y : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 5 = ["כאן", "במכחשתו", "כאן", "בשאין", "מכחשתו"]) ∧
    (report x ≠ report y ↔ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 3 = ["אידי", "ואידי", "כשמואל"] ∧
     (words.drop 6).take 3 = ["כאן", "בשאין", "מכחשתו"]) ∧
    (report d = .uncertain ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoReportsUnderShmuel
