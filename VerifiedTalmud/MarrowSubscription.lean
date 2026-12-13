import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 7:10:2. Samuel distinguishes kinds of portions by accessibility. Yohanan is reported both to allow marrow and to recognize a completed subscription only.
MODEL: Compare initial subscription with recognition after the event. Use the two Yohanan reports as separate readings.
-/
namespace Talmud.MarrowSubscription
open Catalog

def admits (v : Person) (qualifiedReport done : Bool) :=
  v = «rabbi-yochanan-b-napacha» ∧ (qualifiedReport = false ∨ done = true)

theorem disagreement (done : Bool) :
    (admits «rabbi-yochanan-b-napacha» false done ∧
    ¬ admits «rabbi-yochanan-b-napacha» true done) ↔ done=false := by
  cases done <;> simp [admits]

def initial (v : Person) (viaJacob : Bool) (n : Nat) :=
  n=0 ∨ admits v viaJacob false

theorem initialComparison (n : Nat) (q : Bool) :
    (initial «rabbi-yochanan-b-napacha» q n ↔ initial «shmuel-(amora)» false n) ↔
      n=0 ∨ q=true := by
  cases q <;> simp [initial, admits, «rabbi-yochanan-b-napacha», «shmuel-(amora)»]

end Talmud.MarrowSubscription
