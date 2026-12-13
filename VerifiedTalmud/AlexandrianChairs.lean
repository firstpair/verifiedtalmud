import VerifiedTalmud.Catalog
/-! Sukkah 51b:6. SOURCE: the Hebrew has מעשרים ואחד רבוא
per chair. The English reader gives 21,000. MODEL: read a myriad
as ten thousand. Compare bounds in the story, not historical
measurements, and distinguish minimum from exact weight. -/
namespace Talmud.AlexandrianChairs
open Catalog

def words : List String := ["מעשרים", "ואחד", "רבוא"]

def minimum (ws : List String) : Option Nat :=
  if ws = ["מעשרים","ואחד","רבוא"] then some (21*10000) else none

def report (speaker : Person) (baseEnglish : Bool) (xs : List Nat) :=
  speaker=«rabbi-yehudah-b-ilai» ∧ xs.length=71 ∧
    ∀ w ∈ xs, (if baseEnglish then 21000 else (minimum words).getD 0) ≤ w

theorem decoded : minimum words = some 210000 := by decide

theorem lower (xs : List Nat) (b : Nat) (h : ∀ w ∈ xs, b≤w) :
    xs.length*b ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons w ws ih =>
    simp only [List.forall_mem_cons] at h
    simp only [List.length_cons,List.sum_cons,Nat.succ_mul]
    have := ih h.2
    have := h.1
    omega

theorem totals (xs : List Nat) (e : Bool) (h : report «rabbi-yehudah-b-ilai» e xs) :
    (if e then 1491000 else 14910000) ≤ xs.sum := by
  obtain ⟨_,len,H⟩ := h
  have b := lower xs _ H
  rw [len,decoded] at b
  cases e <;> exact b

theorem tight (e : Bool) :
    ∃ xs, report «rabbi-yehudah-b-ilai» e xs ∧ xs.sum = (if e then 1491000 else 14910000) := by
  refine ⟨List.replicate 71 (if e then 21000 else 210000),?_⟩
  cases e <;> simp [report,decoded] <;> decide

theorem impliesEnglish (xs : List Nat) (h : report «rabbi-yehudah-b-ilai» false xs) :
    report «rabbi-yehudah-b-ilai» true xs := by
  simp [report,decoded] at *
  exact ⟨h.1,fun x hx => Nat.le_trans (by decide : 21000≤210000) (h.2 x hx)⟩

theorem gap :
    ∃ xs, report «rabbi-yehudah-b-ilai» true xs ∧ ¬ report «rabbi-yehudah-b-ilai» false xs := by
  obtain ⟨xs,h,l⟩ := tight true
  refine ⟨xs,h,fun a => ?_⟩
  have b := totals _ false a
  simp at l b
  omega

theorem aggregateInsufficient :
    ∃ xs, xs.length=71 ∧ xs.sum=14910000 ∧ ¬ report «rabbi-yehudah-b-ilai» false xs := by
  refine ⟨0 :: 420000 :: List.replicate 69 210000,?_⟩
  simp [report,decoded]

end Talmud.AlexandrianChairs
