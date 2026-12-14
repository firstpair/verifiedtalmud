import VerifiedTalmud.Catalog
/-! 29a:4–5. Separate strict numerical majority from the additional visibility condition raised by Rava. Even assuming visibility, the proposed requirement for slaughter cannot be satisfied at exactly half. -/
namespace Talmud.AbayeVisibleMajority
open Catalog

def paragraph4 : List String := ["אמר", "רבא", "שאני", "לענין", "טרפה", "דבעינן", "רוב", "הנראה", "לעינים"]
def paragraph5 : List String := ["א\"ל", "אביי", "ולא", "כל", "דכן", "הוא", "ומה", "טרפה", "דבמשהו", "מיטרפא", "היכא", "דבעינן", "רובא", "בעינן", "רוב", "הנראה", "לעינים", "שחיטה", "דעד", "דאיכא", "רובא", "לא", "מיתכשרא", "לא", "כ\"ש", "דבעינן", "רוב", "הנראה", "לעינים"]

def words : List String := paragraph4 ++ paragraph5
def evident (cut total : Nat) (visible : Bool) : Prop := total < 2 * cut ∧ visible = true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 10).take 1 = ["אביי"]) else
  false

theorem textualCase (cut total : Nat) (v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 9 = ["אמר", "רבא", "שאני", "לענין", "טרפה", "דבעינן", "רוב", "הנראה", "לעינים"]) ∧
    ((total < 2 * cut ∧ ¬ evident cut total v) ↔ total < 2 * cut ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> simp [evident]

theorem consequence (n : Nat) (v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 2 = ["א\"ל", "אביי"] ∧
     (words.drop 32).take 6 = ["לא", "כ\"ש", "דבעינן", "רוב", "הנראה", "לעינים"]) ∧
    (¬ evident n (2*n) v) := by
  refine ⟨by decide, ?_⟩
  simp [evident]

end Talmud.AbayeVisibleMajority
