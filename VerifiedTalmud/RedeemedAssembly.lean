import VerifiedTalmud.Catalog

namespace Talmud.RedeemedAssembly
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 2:4:1–2.
MODELING: Model the scope of Abraham’s petition in the report by Bevai Abba. The requested conclusion is an object of prayer, not an asserted outcome. Treat lack of a defender as absence of any advocate. -/

def petition (via source petitioner ancestor : Person) (distress : Prop) (speaks : Nat → Prop) :=
  via = «rebbi-bevai-abba» ∧ source = «rabbi-yochanan-b-napacha» ∧
  petitioner = «abraham» ∧ ancestor = «isaac» ∧ distress ∧ ¬ ∃ n, speaks n

theorem combined (d : Prop) (a b : Nat → Prop) :
    petition «rebbi-bevai-abba» «rabbi-yochanan-b-napacha» «abraham» «isaac»
      d (fun n => a n ∨ b n) ↔
    petition «rebbi-bevai-abba» «rabbi-yochanan-b-napacha» «abraham» «isaac» d a ∧
    petition «rebbi-bevai-abba» «rabbi-yochanan-b-napacha» «abraham» «isaac» d b := by
  simp only [petition,true_and,exists_or,not_or]
  exact ⟨fun x => ⟨⟨x.1,x.2.1⟩,⟨x.1,x.2.2⟩⟩,
    fun x => ⟨x.1.1,x.1.2,x.2.2⟩⟩

theorem monotone (d : Prop) (a b : Nat → Prop) (le : ∀ n, a n → b n)
    (h : petition «rebbi-bevai-abba» «rabbi-yochanan-b-napacha» «abraham» «isaac» d b) :
    petition «rebbi-bevai-abba» «rabbi-yochanan-b-napacha» «abraham» «isaac» d a := by
  simp only [petition,true_and] at *
  exact ⟨h.1,fun ⟨n,k⟩ => h.2 ⟨n,le n k⟩⟩

theorem counterexample (i : Nat) :
    petition «rebbi-bevai-abba» «rabbi-yochanan-b-napacha» «abraham» «isaac» True (fun _ => False) ∧
    ¬ petition «rebbi-bevai-abba» «rabbi-yochanan-b-napacha» «abraham» «isaac» True (· = i) := by
  simp [petition]

end Talmud.RedeemedAssembly
