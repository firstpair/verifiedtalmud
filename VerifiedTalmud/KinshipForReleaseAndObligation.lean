import VerifiedTalmud.Catalog
/-! 22a:13. Use Rav Yehuda’s inclusion. Under a common recognition rule, a child of the stated status can preclude a bond even if a brother of that status is present. Contrast the initially proposed exclusion with the conclusion on the next side, keeping the power of the child to exempt fixed. Assume no other child or brother. -/
namespace Talmud.KinshipForReleaseAndObligation
open Catalog

def words : List String := ["ואימא", "הכי", "נמי", "כיון", "דלענין", "יבום", "מיפטר", "נפטר"]
def context22ap12 : List String := ["גמ׳", "מכל", "מקום", "לאתויי", "מאי", "אמר", "רב", "יהודה", "לאתויי", "ממזר", "פשיטא", "אחיו", "הוא", "מהו", "דתימא", "לילף", "אחוה", "אחוה", "מבני", "יעקב", "מה", "להלן", "כשרין", "ולא", "פסולין", "אף", "כאן", "כשרין", "ולא", "פסולין", "קמ\"ל"]
def context22bp1 : List String := ["מיזקק", "נמי", "זקיק:"]


def bond (child brother countChild countBrother : Bool) :=
  !(child && countChild) && brother && countBrother

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context22ap12.drop 5).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem sameTest (c b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (context22ap12.drop 8).take 2 = ["לאתויי", "ממזר"] ∧
     (words.drop 3).take 5 = ["כיון", "דלענין", "יבום", "מיפטר", "נפטר"]) ∧
    (bond c b true true = true ↔ b = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem asymmetry (c b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (context22ap12.drop 8).take 2 = ["לאתויי", "ממזר"] ∧
     (context22bp1.drop 0).take 3 = ["מיזקק", "נמי", "זקיק:"] ∧
     (words.drop 0).take 3 = ["ואימא", "הכי", "נמי"]) ∧
    (bond c b true true ≠ bond c b true false ↔ b = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

end Talmud.KinshipForReleaseAndObligation
