import VerifiedTalmud.Catalog
/-! 91a:5–6. Rav Pappa identifies the sons’ marriage-contract provision. The rejected and accepted readings agree about the woman and differ specifically for her descendants. Track Torah and rabbinic grounds as an ordered pair. Both families require ḥalitza and neither performs levirate marriage, despite the different grounds for release. -/
namespace Talmud.HeirsAndTheTwoSetsOfBrothers
open Catalog

def paragraph5 : List String := ["פשיטא", "מהו", "דתימא", "לדידה", "דעבדא", "איסורא", "קנסוה", "רבנן", "לזרעה", "לא", "קנסו", "רבנן", "קמ\"ל:"]
def paragraph6 : List String := ["אחיו", "של", "זה", "ואחיו", "של", "זה", "חולצין", "ולא", "מייבמין:", "אחיו", "של", "ראשון", "חולץ", "מדאורייתא", "ולא", "מייבם", "מדרבנן", "אחיו", "של", "שני", "חולץ", "מדרבנן", "ולא", "מייבם", "לא", "מדאורייתא", "ולא", "מדרבנן:"]

def words : List String := paragraph5 ++ paragraph6
def context91ap4 : List String := ["ואין", "יורשיו", "של", "זה", "ויורשיו", "של", "זה", "יורשין", "כתובתה", "וכו':", "כתובה", "מאי", "עבידתה", "אמר", "רב", "פפא", "כתובת", "בנין", "דיכרין"]
def excluded (mother extendPenalty : Bool) := mother || extendPenalty
def release (first : Bool) := (first, !first)
def effective (grounds : Bool × Bool) := grounds.1 || grounds.2
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context91ap4.drop 13).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (mother : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 10 = ["לדידה", "דעבדא", "איסורא", "קנסוה", "רבנן", "לזרעה", "לא", "קנסו", "רבנן", "קמ\"ל:"]) ∧
    (((context91ap4.drop 16).take 3 = ["כתובת", "בנין", "דיכרין"]) ∧ (excluded mother true ≠ excluded mother false ↔ mother = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases mother <;> decide

theorem consequence (first : Bool) :
    ((words.drop 13).take 9 = ["אחיו", "של", "זה", "ואחיו", "של", "זה", "חולצין", "ולא", "מייבמין:"] ∧
     (words.drop 22).take 5 = ["אחיו", "של", "ראשון", "חולץ", "מדאורייתא"] ∧
     (words.drop 30).take 5 = ["אחיו", "של", "שני", "חולץ", "מדרבנן"]) ∧
    (effective (release first) = true ∧ release first ≠ release (!first)) := by
  refine ⟨by decide, ?_⟩
  cases first <;> decide

end Talmud.HeirsAndTheTwoSetsOfBrothers
