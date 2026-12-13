import VerifiedTalmud.Catalog
/-! Keritot 6a:15,23 and 6b:7–11. SOURCE: Rav Huna reads
the second plural after three specified items as a match for the
whole preceding group. The alternate proposal simply repeats two.
MODEL: restrict the count and weight check to the eleven main entries. -/
namespace Talmud.ElevenSpices
open Catalog

def specified : List String := ["נטף", "ושחלת", "וחלבנה"]
def ending : List String := ["ולבונה", "זכה"]

def tradition (sage recipient : Person) (n : Nat) :=
  sage = «rabbi-yochanan-b-napacha» ∧ recipient = «moses» ∧ n = 11

def count (p : Option Person) (first middle last : Nat) :=
  let left := first + middle
  left + (if p = some «rav-huna» then left else first) + last

theorem words :
    specified = ["נטף","ושחלת","וחלבנה"] ∧
    ending = ["ולבונה","זכה"] ∧
    tradition «rabbi-yochanan-b-napacha» «moses» (count (some «rav-huna») 2 specified.length 1) := by
  unfold tradition; decide

theorem contrast (a b c : Nat) :
    count (some «rav-huna») a b c = count none a b c + b := by
  simp [count]; omega

theorem placement (a b c : Nat) :
    count (some «rav-huna») a b c = count (some «rav-huna») a 0 (b+c) ↔ b = 0 := by
  simp [count]; omega

theorem repeated (a b : Nat) :
    tradition «rabbi-yochanan-b-napacha» «moses» (count (some «rav-huna») a b 1) ↔ a+b = 5 := by
  simp [tradition,count]; omega

theorem forced (a : Nat) :
    tradition «rabbi-yochanan-b-napacha» «moses» (count (some «rav-huna») a specified.length 1) ↔ a = 2 := by
  simp [tradition,count,specified]; omega

theorem objection :
    count none 2 specified.length 1 = 8 ∧ ¬ tradition «rabbi-yochanan-b-napacha» «moses» (count none 2 specified.length 1) := by
  unfold tradition; decide

def weights : List Nat := [70,70,70,70,16,16,16,16,12,3,9]

theorem crosscheck :
    tradition «rabbi-yochanan-b-napacha» «moses» weights.length ∧
    count (some «rav-huna») 2 specified.length 1 = weights.length ∧ weights.sum = 365 + 3 := by
  unfold tradition; decide

theorem allocation (x y : Nat) (h : 4*x + 4*y + 12+3+9 = 365+3) :
    x+y = 86 ∧ (x = 70 ↔ y = 16) := by omega

theorem ambiguity : ∃ xs : List Nat, xs.sum = weights.sum ∧ tradition «rabbi-yochanan-b-napacha» «moses» xs.length ∧
    70 ∉ xs := by
  refine ⟨[69,69,69,69,17,17,17,17,12,3,9],?_⟩
  unfold tradition; decide

end Talmud.ElevenSpices
