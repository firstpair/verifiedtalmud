import VerifiedTalmud.Catalog
/-! 130b:11. Within the example take the same kind of injury at two distinct sites. A classification which forgets the site cannot determine the stated outcome. The passage assigns opposite outcomes to the two locations. Retain that contrast only for the pair under discussion. -/
namespace Talmud.TheLimitOfAnalogyInTereifot
open Catalog

def words : List String := ["דתניא", "אין", "אומרים", "בטרפות", "זו", "דומה", "לזו", "ואל", "תתמה", "שהרי", "חותכה", "מכאן", "ומתה", "חותכה", "מכאן", "וחיתה"]
def context130bp10 : List String := ["אמר", "רב", "אשי", "הכי", "קאמר", "ובלבד", "שלא", "ידמה", "בטרפות"]
def context130bp9 : List String := ["מאי", "ובלבד", "שלא", "ידמה", "והא", "כל", "התורה", "כולה", "דמויי", "מדמינן", "לה"]


inductive Site where
  | oneSide | otherSide
  deriving DecidableEq
def outcome : Site → Bool
  | .oneSide => false
  | .otherSide => true
def sameKind (_place : Site) : Nat := 1

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context130bp10.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem counterexample :
    (inPassage «rav-ashi» = true ∧
     (context130bp9.drop 4).take 7 = ["והא", "כל", "התורה", "כולה", "דמויי", "מדמינן", "לה"] ∧
     (words.drop 1).take 6 = ["אין", "אומרים", "בטרפות", "זו", "דומה", "לזו"]) ∧
    (¬ ∃ f : Nat → Bool, ∀ p, f (sameKind p) = outcome p) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f, h⟩
  have a := h .oneSide
  have b := h .otherSide
  simp [sameKind, outcome] at a b
  simp [a] at b

theorem location (a b : Site) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 10).take 6 = ["חותכה", "מכאן", "ומתה", "חותכה", "מכאן", "וחיתה"]) ∧
    ((outcome a = outcome b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheLimitOfAnalogyInTereifot
