import VerifiedTalmud.Catalog
/-! 60b:24–26. The aligned edition identifies David as the subject of “saved it.” Test the two readings of preservation against the two possible outcomes. An outcome compatible with both readings need not determine which question David actually asked. -/
namespace Talmud.WhatDavidSavedInTheField
open Catalog

def paragraph24 : List String := ["בשלמא", "למאן", "דאמר", "למקלי", "היינו", "דכתיב", "(שמואל", "ב", "כג,", "יב)", "ויתיצב", "בתוך", "החלקה", "ויצילה", "אלא", "למ\"ד", "לאחלופי", "מאי", "ויצילה"]
def paragraph25 : List String := ["דלא", "שבק", "להו", "לאחלופי"]
def paragraph26 : List String := ["בשלמא", "הני", "תרתי", "היינו", "דכתיב", "תרי", "קראי"]

def words : List String := paragraph24 ++ paragraph25 ++ paragraph26
inductive Threat1269 where
  | burning | exchange
  deriving DecidableEq
open Threat1269
abbrev saved1269 (t : Threat1269) (burned exchanged : Bool) := match t with
  | burning => !burned
  | exchange => !exchanged

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 13).take 1 = ["ויצילה"]) else
  false

theorem textualCase (b e : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 1).take 3 = ["למאן", "דאמר", "למקלי"] ∧
     (words.drop 14).take 5 = ["אלא", "למ\"ד", "לאחלופי", "מאי", "ויצילה"] ∧
     (words.drop 19).take 4 = ["דלא", "שבק", "להו", "לאחלופי"]) ∧
    (saved1269 burning b e ≠ saved1269 exchange b e ↔ b ≠ e) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

theorem consequence (b e : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 19).take 4 = ["דלא", "שבק", "להו", "לאחלופי"] ∧
     (words.drop 23).take 7 = ["בשלמא", "הני", "תרתי", "היינו", "דכתיב", "תרי", "קראי"]) ∧
    ((saved1269 burning b e = true ∧ saved1269 exchange b e = true) ↔ b = false ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

end Talmud.WhatDavidSavedInTheField
