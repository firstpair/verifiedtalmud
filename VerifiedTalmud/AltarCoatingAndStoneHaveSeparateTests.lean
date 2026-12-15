import VerifiedTalmud.Catalog
/-! 18a:1–2. Assign the larger test to the coating and the snagging test to the stone. Avoid converting lengths and volumes. Retain the olive-bulk as a separate criterion. The spelling does not distinguish numbered Eliezer ben Yaakov entries. -/
namespace Talmud.AltarCoatingAndStoneHaveSeparateTests
open Catalog

def paragraph1 : List String := ["וכמה", "פגימת", "המזבח", "כדי", "שתחגור", "בה", "צפורן"]
def paragraph2 : List String := ["מיתיבי", "כמה", "פגימת", "המזבח", "ר'", "שמעון", "בן", "יוחאי", "אומר", "טפח", "ר\"א", "בן", "יעקב", "אומר", "כזית", "לא", "קשיא", "הא", "בסידא", "הא", "באבנא"]

def words : List String := paragraph1 ++ paragraph2
abbrev authority := «shimon-bar-yochai»
inductive Test where | nail | handbreadth | olive deriving DecidableEq
abbrev criterion (coating shimon : Bool) := if coating then (if shimon then Test.handbreadth else .olive) else .nail

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 4 = ["ר'", "שמעון", "בן", "יוחאי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 4 = ["כדי", "שתחגור", "בה", "צפורן"] ∧
     (words.drop 11).take 6 = ["ר'", "שמעון", "בן", "יוחאי", "אומר", "טפח"] ∧
     (words.drop 24).take 4 = ["הא", "בסידא", "הא", "באבנא"]) ∧
    (authority = «shimon-bar-yochai» ∧ (criterion c true = .handbreadth ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 5 = ["ר\"א", "בן", "יעקב", "אומר", "כזית"] ∧
     (words.drop 22).take 6 = ["לא", "קשיא", "הא", "בסידא", "הא", "באבנא"]) ∧
    (criterion c true ≠ criterion c false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AltarCoatingAndStoneHaveSeparateTests
