import VerifiedTalmud.Catalog
import VerifiedTalmud.Nazir
/-! Nazir 5a:15–19, 5b:1–3. SOURCE: יהיה is read numerically by
Rav Mattana. Bar Padda's 29 is the reported tally, not an independent
recount of the Pentateuch. MODEL: the partial alphabet rejects any
unrecognized character. Connect the reading to the existing schedule. -/
namespace Talmud.VowLetters
open Catalog

def word : List String := ["יהיה"]
def tally : List String := ["ל'", "חסר", "אחת"]

open Nazir

def value : List Char → Option Nat
  | [] => some 0
  | 'י'::cs => (value cs).map (10 + ·)
  | 'ה'::cs => (value cs).map (5 + ·)
  | _::_ => none

def number (p : Person) (words : List String) : Option Nat :=
  if p = «rav-matenah» then
    match words with
    | [w] => value w.toList
    | _ => none
  else if p = «bar-padda» ∧ words = ["ל'", "חסר", "אחת"] then some (30-1) else none

theorem sum (xs ys : List Char) :
    value (xs++ys) = (value xs).bind (fun a => (value ys).map (a + ·)) := by
  induction xs with
  | nil => simp [value]
  | cons c cs ih =>
    by_cases i : c = 'י'
    · subst c; simp only [List.cons_append,value,ih]; cases value cs <;> simp [Nat.add_assoc,Function.comp_def]
    by_cases h : c = 'ה'
    · subst c; simp only [List.cons_append,value,ih]; cases value cs <;> simp [Nat.add_assoc,Function.comp_def]
    simp [value]

theorem letters_formula (cs : List Char) (n : Nat) (h : value cs = some n) :
    n = 5*cs.length + 5*cs.count 'י' := by
  induction cs generalizing n with
  | nil => simp [value] at h; simp; omega
  | cons c cs ih =>
    by_cases i : c = 'י'
    · subst c; simp [value] at h
      obtain ⟨a,e,rfl⟩ := h
      have := ih a e
      simp; omega
    by_cases b : c = 'ה'
    · subst c; simp [value] at h
      obtain ⟨a,e,rfl⟩ := h
      have := ih a e
      simp; omega
    simp [value] at h

theorem read : number «rav-matenah» word = some 30 ∧ number «bar-padda» tally = some 29 := by decide

theorem no_spelling (w : String) : number «rav-matenah» [w] ≠ number «bar-padda» tally := by
  rw [read.2]
  intro h
  have := letters_formula w.toList 29 h
  omega

theorem four (cs : List Char) (n : Nat) (a : cs.length = 4) (h : value cs = some n) :
    n = 30 ↔ cs.count 'י' = 2 := by
  have := letters_formula cs n h; omega

theorem underdetermined :
    number «rav-matenah» ["ייהה"] = number «rav-matenah» word ∧ ["ייהה"] ≠ word := by decide

theorem schedule (n : Nat) :
    (number «rav-matenah» word = some n ↔ target .partialDay = n) ∧
    (number «bar-padda» tally = some n ↔ target .shorter = n) := by
  rw [read.1,read.2]; simp [target]

theorem both (a b start last : Nat) (m : number «rav-matenah» word = some a) (p : number «bar-padda» tally = some b) :
    a = b+1 ∧ (start+a ≤ last+1 ↔ start+b ≤ last) ∧
    (start+b ≤ last ∧ last < start+a ↔ last = start+29) := by
  rw [read.1] at m
  rw [read.2] at p
  simp at m p; omega

end Talmud.VowLetters
