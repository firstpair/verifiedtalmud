import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 8:1:3. Joshua ben Levi answers the question about quantity.
MODEL: count integral subunits with a variable quarter-log conversion.
Apply only the opening threshold report, not the later dispute.
-/
namespace Talmud.QuartariusBoundary
open Catalog

def clear (teacher : Person) (unit amount : Nat) :=
  teacher = «rabbi-yehoshua-b-levi» ∧ amount ≤ unit

theorem pooled (u a b : Nat) (h : clear «rabbi-yehoshua-b-levi» u a) :
    clear «rabbi-yehoshua-b-levi» u (a+b) ↔ b ≤ u-a := by
  simp [clear] at *
  omega

theorem strictAlternative (u n : Nat) :
    ¬(clear «rabbi-yehoshua-b-levi» u n ↔ n < u) ↔ n = u := by
  simp [clear]
  omega

theorem twoSamples (u n : Nat) :
    (∃ a b, a+b=n ∧ clear «rabbi-yehoshua-b-levi» u a ∧
      clear «rabbi-yehoshua-b-levi» u b ∧ ¬clear «rabbi-yehoshua-b-levi» u n) ↔
        u<n ∧ n≤2*u := by
  constructor
  · rintro ⟨a,b,h,k,l,m⟩
    simp [clear] at *
    omega
  · exact fun h => ⟨u,n-u,by simp [clear]; omega⟩

end Talmud.QuartariusBoundary
