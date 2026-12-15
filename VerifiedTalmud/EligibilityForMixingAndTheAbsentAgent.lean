import VerifiedTalmud.Catalog
/-! 81b:7–8. For a case subject to the requirement, distinguish the ability to perform the act from its actual performance. The answer treats the interruption between taking and bringing as an exemption from recitation. The fruits are still brought. -/
namespace Talmud.EligibilityForMixingAndTheAbsentAgent
open Catalog

def paragraph7 : List String := ["ולא", "והאמר", "ר'", "זירא", "כל", "הראוי", "לבילה", "אין", "בילה", "מעכבת", "בו", "ושאינו", "ראוי", "לבילה", "בילה", "מעכבת", "בו"]
def paragraph8 : List String := ["דעביד", "להו", "כר'", "יוסי", "בר", "חנינא", "דאמר", "בצרן", "ושגרן", "ביד", "שליח", "ומת", "שליח", "בדרך", "מביא", "ואינו", "קורא", "מאי", "טעמא", "דכתיב", "(דברים", "כו,", "ב)", "ולקחת", "והבאת"]

def words : List String := paragraph7 ++ paragraph8
abbrev omissionAllowed (obligated eligible : Bool) := !obligated || eligible

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 2 = ["ר'", "זירא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 19).take 4 = ["כר'", "יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 4).take 13 = ["כל", "הראוי", "לבילה", "אין", "בילה", "מעכבת", "בו", "ושאינו", "ראוי", "לבילה", "בילה", "מעכבת", "בו"]) ∧
    (omissionAllowed true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 24).take 10 = ["בצרן", "ושגרן", "ביד", "שליח", "ומת", "שליח", "בדרך", "מביא", "ואינו", "קורא"] ∧
     (words.drop 40).take 2 = ["ולקחת", "והבאת"]) ∧
    (omissionAllowed false e = true ∧ omissionAllowed true false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.EligibilityForMixingAndTheAbsentAgent
