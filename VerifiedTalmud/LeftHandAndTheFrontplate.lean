import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25a:6–8. The spoon is properly carried on the left, and the proposed error concerns the officiant. Encode only necessary tests. Abaye asks whether an offense was overridden. Rav Ashi asks whether the defect inheres in the sacred object. -/
namespace Talmud.LeftHandAndTheFrontplate
open Catalog

def paragraph6 : List String := ["מתקיף", "לה", "רבי", "אילעא", "אימא", "עון", "שמאל", "שהותר", "מכללו", "ביום", "הכפורים"]
def paragraph7 : List String := ["אמר", "ליה", "אביי", "אמר", "קרא", "עון", "עון", "שהיה", "בו", "ודחיתיו", "לאפוקי", "יוה\"כ", "דהכשירו", "בשמאל", "הוא"]
def paragraph8 : List String := ["רב", "אשי", "אמר", "עון", "הקדשים", "ולא", "עון", "המקדישין"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev passes (ashi deferred intrinsic : Bool) := if ashi then intrinsic else deferred

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilaa» then decide ((words.drop 2).take 2 = ["רבי", "אילעא"]) else
  if p = «abaye» then decide ((words.drop 13).take 1 = ["אביי"]) else
  if p = «rav-ashi» then decide ((words.drop 26).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-ilaa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 7 = ["אימא", "עון", "שמאל", "שהותר", "מכללו", "ביום", "הכפורים"] ∧
     (words.drop 21).take 5 = ["לאפוקי", "יוה\"כ", "דהכשירו", "בשמאל", "הוא"] ∧
     (words.drop 29).take 5 = ["עון", "הקדשים", "ולא", "עון", "המקדישין"]) ∧
    (passes a false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d i : Bool) :
    (inPassage «rabbi-ilaa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 17).take 4 = ["עון", "שהיה", "בו", "ודחיתיו"] ∧
     (words.drop 29).take 5 = ["עון", "הקדשים", "ולא", "עון", "המקדישין"]) ∧
    (passes false d i ≠ passes true d i ↔ d ≠ i) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

end Talmud.LeftHandAndTheFrontplate
