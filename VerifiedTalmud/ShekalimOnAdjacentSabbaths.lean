import VerifiedTalmud.Catalog
/-! 30a:5–6. Number Sabbaths consecutively. The proposed repetition accommodates either order of the special and regular readings. Assume the proposed adjacent weeks and the later placement challenged in the discussion. -/
namespace Talmud.ShekalimOnAdjacentSabbaths
open Catalog

def paragraph5 : List String := ["אמר", "לך", "ר'", "יצחק", "נפחא", "ולאביי", "מי", "ניחא", "תינח", "לפניה", "לאחריה", "היכי", "משכחת", "לה"]
def paragraph6 : List String := ["אלא", "מאי", "אית", "לך", "למימר", "כופלה", "בשבתות", "הכא", "נמי", "כופלה", "בשבתות"]

def words : List String := paragraph5 ++ paragraph6
abbrev adjacent (special regular : Nat) := special + 1 = regular ∨ regular + 1 = special

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 2).take 3 = ["ר'", "יצחק", "נפחא"]) else
  if p = «abaye» then decide ((words.drop 5).take 1 = ["ולאביי"]) else
  false

theorem textualCase (s r : Nat) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 6 = ["תינח", "לפניה", "לאחריה", "היכי", "משכחת", "לה"] ∧
     (words.drop 19).take 2 = ["כופלה", "בשבתות"]) ∧
    (adjacent s r ↔ adjacent r s) := by
  refine ⟨by decide, ?_⟩
  unfold adjacent; omega

theorem consequence (s r : Nat) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 19).take 6 = ["כופלה", "בשבתות", "הכא", "נמי", "כופלה", "בשבתות"]) ∧
    (adjacent s r → r < s → s = r + 1) := by
  refine ⟨by decide, ?_⟩
  unfold adjacent; omega

end Talmud.ShekalimOnAdjacentSabbaths
