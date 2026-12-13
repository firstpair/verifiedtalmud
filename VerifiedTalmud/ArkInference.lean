import VerifiedTalmud.Catalog
/-! 35a:14–16. Formalize the a fortiori inference as a conditional on downward closure under removing the bearers’ load. Model no physical mechanism. Necessity of that premise is tested separately. -/
namespace Talmud.ArkInference
open Catalog

def question : List String := ["עוזא", "נושאיו", "נשא", "עצמו", "לא", "כל", "שכן"]

def downward (supports : Nat → Prop) := ∀ m n, m ≤ n → supports n → supports m
def needed (p : Person) (supports : Nat → Prop) (ark : Nat) :=
  p = «uzzah» ∧ ¬supports ark
theorem stronger (s : Nat → Prop) (h : downward s) (a b : Nat) (e : s (a+b)) :
    ¬needed «uzzah» s a := fun t => t.2 (h a (a+b) (by omega) e)
theorem reconstruct (s : Nat → Prop) :
    (∀ a b, s (a+b) → ¬needed «uzzah» s a) ↔ downward s := by
  classical
  constructor
  · intro law m n le hn
    apply Classical.byContradiction; intro fail
    exact law m (n-m) (by rwa [Nat.add_sub_of_le le]) ⟨rfl,fail⟩
  · exact stronger s
theorem countermodel : ∃ s : Nat → Prop, s (1+1) ∧ needed «uzzah» s 1 :=
  ⟨fun n => n = 2,rfl,⟨rfl,by decide⟩⟩

end Talmud.ArkInference
