import VerifiedTalmud.Catalog

namespace Talmud.FamineTexts
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 2:3:1.
MODELING: Only the two recitation slots of this fast-day service are modeled. Encode Judah’s substitution of famine and drought for remembrances and shofar passages while retaining the closing blessings. -/

inductive Passage where
  | remembrances | shofar | famine | drought
  deriving DecidableEq

def replaceText (p : Option Person) (t : Passage) :=
  if p=some «rabbi-yehudah-b-ilai» then
    match t with
    | .remembrances => Passage.famine
    | .shofar => .drought
    | other => other
  else t

def recite (p : Option Person) (item : Passage × Nat) :=
  (replaceText p item.1, item.2)

theorem stable (x : Passage × Nat) : recite (some «rabbi-yehudah-b-ilai») (recite (some «rabbi-yehudah-b-ilai») x) = recite (some «rabbi-yehudah-b-ilai») x ∧ (recite (some «rabbi-yehudah-b-ilai») x).2=x.2 := by
  rcases x with ⟨t,n⟩
  cases t <;> simp [recite,replaceText]

theorem injective (a b : Passage) (m n : Nat) (h : a=.remembrances ∨ a=.shofar) (k : b=.remembrances ∨ b=.shofar) : recite (some «rabbi-yehudah-b-ilai») (a,m) = recite (some «rabbi-yehudah-b-ilai») (b,n) ↔ a=b ∧ m=n := by
  rcases h with rfl | rfl <;> rcases k with rfl | rfl <;> simp [recite,replaceText]

end Talmud.FamineTexts
