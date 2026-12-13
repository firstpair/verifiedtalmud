import VerifiedTalmud.Catalog

/-!
Bava Batra 14b:8–10. Two independent objections to ordering the
prophets strictly by time. We model only the order discussed in
this baraita. "Destruction" and "consolation" summarize the passage's
characterization of beginnings and endings, not the full contents.
-/
namespace Talmud.BookOrder
open Catalog

abbrev Rank := Person → Nat

def earliest (time : Rank) (p : Person) (others : List Person) :=
  ∀ q ∈ others, time p < time q

def grouped (book : Rank) (p : Person) (others : List Person) :=
  ∀ q ∈ others, book p = book q

def precedesCollection (book : Rank) (p : Person) (others : List Person) :=
  ∀ q ∈ others, book p < book q

theorem first_is_relative (time : Rank)
    (h : earliest time «hoshea-(the-prophet)» [isaiah,amos,micah])
    (m : time moses < time «hoshea-(the-prophet)») :
    earliest time moses [«hoshea-(the-prophet)»,isaiah,amos,micah] ∧
    ¬ earliest time «hoshea-(the-prophet)» [moses,isaiah,amos,micah] := by
  simp [earliest] at *
  omega

theorem twelve (book : Rank)
    (h : grouped book «hoshea-(the-prophet)» [haggai,zechariah,malachi]) :
    precedesCollection book isaiah [haggai,zechariah,malachi] ↔
      book isaiah < book «hoshea-(the-prophet)» := by
  simp [precedesCollection,grouped] at *
  omega

theorem chronological_conflict (book time : Rank)
    (h : earliest time «hoshea-(the-prophet)» [isaiah,amos,micah])
    (g : grouped book «hoshea-(the-prophet)» [haggai,zechariah,malachi])
    (i : precedesCollection book isaiah [haggai,zechariah,malachi]) :
    ¬ (∀ p q, time p < time q → book p ≤ book q) := by
  intro monotone
  have hb := (twelve book g).mp i
  have contra := monotone _ _ (h isaiah (by simp))
  omega

theorem separate_scroll (book : Rank)
    (before : book «hoshea-(the-prophet)» < book isaiah)
    (after : precedesCollection book isaiah [haggai,zechariah,malachi]) :
    ∀ p ∈ [haggai,zechariah,malachi], book p ≠ book «hoshea-(the-prophet)» := by
  intro p hp
  have h := after p hp
  omega

inductive Theme | ruin | comfort deriving DecidableEq
open Theme

def opening (p : Person) := if p = isaiah then comfort else ruin
def closing (p : Person) := if p = jeremiah then ruin else comfort

def usesThree (a b c : Person) :=
  a ∈ [jeremiah,ezekiel,isaiah] ∧ b ∈ [jeremiah,ezekiel,isaiah] ∧
  c ∈ [jeremiah,ezekiel,isaiah] ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

def joins (a b c : Person) :=
  opening a = ruin ∧ closing a = opening b ∧ closing b = opening c

theorem unique_order (a b c : Person) (u : usesThree a b c) :
    joins a b c ↔ a = jeremiah ∧ b = ezekiel ∧ c = isaiah := by
  have h₁ : jeremiah ≠ isaiah := by decide
  have h₂ : jeremiah ≠ ezekiel := by decide
  have h₃ : ezekiel ≠ isaiah := by decide
  simp [usesThree] at u
  unfold joins opening closing
  grind

theorem transition_book (a b c : Person) (u : usesThree a b c) (h : joins a b c) :
    ∀ p ∈ [a,b,c], opening p ≠ closing p ↔ p = ezekiel := by
  obtain ⟨rfl,rfl,rfl⟩ := (unique_order a b c u).mp h
  intro p hp
  simp at hp
  rcases hp with rfl | rfl | rfl <;> decide

def ordered (time : Rank) (a b c : Person) := time a ≤ time b ∧ time b ≤ time c

theorem no_shared_order (time : Rank) (hi : earliest time isaiah [jeremiah,ezekiel])
    (a b c : Person) (u : usesThree a b c) (h : joins a b c) :
    ¬ ordered time a b c := by
  obtain ⟨rfl,rfl,rfl⟩ := (unique_order a b c u).mp h
  simp [earliest,ordered] at *
  omega

/-- If the beginning after Kings is left free, do the two internal
    joins by themselves already suffice? -/
theorem internal_order (a b c : Person) (u : usesThree a b c)
    (ab : closing a = opening b) (bc : closing b = opening c) :
    a = jeremiah ∧ b = ezekiel ∧ c = isaiah := by
  have h₁ : jeremiah ≠ isaiah := by decide
  have h₂ : jeremiah ≠ ezekiel := by decide
  have h₃ : ezekiel ≠ isaiah := by decide
  simp [usesThree] at u
  unfold closing opening at ab bc
  grind
end Talmud.BookOrder
