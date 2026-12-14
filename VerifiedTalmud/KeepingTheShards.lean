import VerifiedTalmud.Catalog
/-! 29a:12–13. The question asks what intention there is in abandoning. Rav Yosef and Rav Ashi give the same explanation. -/
namespace Talmud.KeepingTheShards
open Catalog

def paragraph12 : List String := ["מפקיר", "נזקיו", "מאי", "מתכוין", "איכא"]
def paragraph13 : List String := ["אמר", "רב", "יוסף", "במתכוין", "לזכות", "בחרסיה", "וכן", "אמר", "רב", "אשי", "במתכוין", "לזכות", "בחרסיה"]

def words : List String := paragraph12 ++ paragraph13
abbrev liable (abandoned intendsToKeep : Bool) := !abandoned || intendsToKeep

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 2 = ["רב", "יוסף"]) else
  if p = «rav-ashi» then decide ((words.drop 13).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 5 = ["מפקיר", "נזקיו", "מאי", "מתכוין", "איכא"]) ∧
    (liable true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 8).take 3 = ["במתכוין", "לזכות", "בחרסיה"]) ∧
    (liable a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.KeepingTheShards
