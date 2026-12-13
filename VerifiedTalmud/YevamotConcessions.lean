import VerifiedTalmud.Catalog

namespace Talmud.YevamotConcessions
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:2:1–4.
MODELING: Formalize the proposed direction of concessions in paragraph four. Rank the three clauses by inclusion, assigning zero to Simeon’s co-wife rule, one to Yose’s ketubah and two to Eleazar’s rights. Avoid identifying the unqualified Eleazar. This is independent of the later court-offering discussion. -/

def accepts (p : Person) (claim : Nat) :=
 (p=«shimon-bar-yochai» ∧ claim=0) ∨ (p=«rabbi-yose-b-chalafta» ∧ claim≤1)

theorem includesClaim (n : Nat) (h : accepts «shimon-bar-yochai» n) : accepts «rabbi-yose-b-chalafta» n := by
  have ne : «shimon-bar-yochai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold accepts at *; grind

theorem difference (n : Nat) : accepts «rabbi-yose-b-chalafta» n ∧ ¬accepts «shimon-bar-yochai» n ↔ n=1 := by
  have ne : «shimon-bar-yochai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold accepts; grind

theorem shared (n : Nat) (h : n≤2) : (accepts «rabbi-yose-b-chalafta» n ↔ accepts «shimon-bar-yochai» n) ↔ n=0 ∨ n=2 := by
  have ne : «shimon-bar-yochai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold accepts; grind

/- SOURCE: Jerusalem Talmud Yevamot 10:2:2.
MODELING: Independently test Yose’s paired implications for disqualification. These concern the treatment of oneself and others, without imposing the rule on Eleazar. -/

def consistent (p : Person) (others self : Prop) :=
 p=«rabbi-yose-b-chalafta» ∧ (others → self) ∧ (¬others → ¬self)

theorem converse (a b : Prop) (h : consistent «rabbi-yose-b-chalafta» a b) : b → a := by
  unfold consistent at *
  grind

theorem independent (a b : Prop) : (a → b) ∧ ¬consistent «rabbi-yose-b-chalafta» a b ↔ ¬a ∧ b := by
  unfold consistent at *
  grind

end Talmud.YevamotConcessions
