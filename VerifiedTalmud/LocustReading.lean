import VerifiedTalmud.Catalog

namespace Talmud.LocustReading
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 9:7:1–7.
MODELING: Use the repeated Hebrew חי טמא for Judah, a live impure locust. The English twice says dead instead. Model the toy exception for the live impure case and the paragraph seven fig threshold for the pure case. A positive quantity is measured on a fixed integral scale. -/

def threshold (p : Person) (impure alive : Prop) (fig q : Nat) :=
  p=«rabbi-yehudah-b-ilai» ∧ ((impure ∧ alive ∧ 0<q) ∨ (¬impure ∧ fig≤q))
def toy (p : Person) (hebrew : Bool) (alive : Prop) (q : Nat) :=
  p=«rabbi-yehudah-b-ilai» ∧ 0<q ∧ (if hebrew then alive else ¬alive)

theorem gap (f q : Nat) :
    (threshold «rabbi-yehudah-b-ilai» True True f q ∧
    ¬threshold «rabbi-yehudah-b-ilai» False True f q) ↔ 0<q ∧ q<f := by
  simp [threshold]

theorem pure (f q : Nat) :
    threshold «rabbi-yehudah-b-ilai» False True f q ↔
    threshold «rabbi-yehudah-b-ilai» False False f q := by
  simp [threshold]

theorem witnessConflict (alive : Prop) (q : Nat) :
    (toy «rabbi-yehudah-b-ilai» true alive q ↔ toy «rabbi-yehudah-b-ilai» false alive q) ↔ q=0 := by
  by_cases h : alive <;> simp [toy,h]

end Talmud.LocustReading
