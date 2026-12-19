import VerifiedTalmud.Catalog
/-! 28a:4–6. Model one use per occurrence, with an extra use for the conjunction under the competing reading. Two occurrences already suffice for husband and paramour on either interpretation. Rabbi Yehuda HaNasi counts two occurrences in the parallel prohibition. The ensuing contrast assigns the conjunction reading to Rabbi Akiva, doubling the three water clauses. -/
namespace Talmud.TheRepeatedWordsAndTheConjunction
open Catalog

def paragraph4 : List String := ["שנאמר", "ובאו", "ובאו", "איבעיא", "להו", "באו", "ובאו", "קאמר", "או", "ובאו", "ובאו", "קאמר"]
def paragraph5 : List String := ["ת\"ש", "כשם", "שאסורה", "לבעל", "כך", "אסורה", "לבועל", "שנאמר", "נטמאה", "ונטמאה"]
def paragraph6 : List String := ["ועדיין", "תיבעי", "נטמאה", "נטמאה", "קאמר", "או", "נטמאה", "ונטמאה", "קאמר"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
def context28ap7 : List String := ["ת\"ש", "מדקתני", "סיפא", "רבי", "אומר", "שני", "פעמים", "האמורין", "בפרשה", "ונטמאה", "ונטמאה", "אחד", "לבעל", "ואחד", "לבועל", "מכלל", "דרבי", "עקיבא", "ווי", "קדריש"]
def context28ap8 : List String := ["הלכך", "לרבי", "עקיבא", "שיתא", "קראי", "כתיבי"]
def readings (prefixed : Bool) (copies : Nat) := if prefixed then copies + copies else copies
def both (prefixed : Bool) := decide (2 ≤ readings prefixed 2)
def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((context28ap7.drop 3).take 4 = ["רבי", "אומר", "שני", "פעמים"]) else
  if p = «rabbi-akiva» then decide ((context28ap7.drop 16).take 2 = ["דרבי", "עקיבא"]) else
  false

theorem textualCase (mode : Bool) :
    ((words.drop 5).take 7 = ["באו", "ובאו", "קאמר", "או", "ובאו", "ובאו", "קאמר"] ∧
     (words.drop 13).take 6 = ["כשם", "שאסורה", "לבעל", "כך", "אסורה", "לבועל"] ∧
     (words.drop 24).take 7 = ["נטמאה", "נטמאה", "קאמר", "או", "נטמאה", "ונטמאה", "קאמר"]) ∧
    (both mode = true ∧ readings true 2 ≠ readings false 2) := by
  refine ⟨by decide, ?_⟩
  cases mode <;> decide

theorem consequence (mode : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 27).take 4 = ["או", "נטמאה", "ונטמאה", "קאמר"]) ∧
    (((context28ap7.drop 15).take 5 = ["מכלל", "דרבי", "עקיבא", "ווי", "קדריש"] ∧ (context28ap8.drop 1).take 5 = ["לרבי", "עקיבא", "שיתא", "קראי", "כתיבי"]) ∧ (readings mode 3 = 6 ↔ mode = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases mode <;> decide

end Talmud.TheRepeatedWordsAndTheConjunction
