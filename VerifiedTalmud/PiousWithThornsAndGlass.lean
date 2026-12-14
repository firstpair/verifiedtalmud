import VerifiedTalmud.Catalog
/-! 30a:16–18. The number is the depth in handbreadths, three, so that the plough would not reach them. The flags mark Rava’s view and the alternative version of it. 0 stands for the laws of damages (Rav Yehuda), 1 for Avot and 2 for Blessings. -/
namespace Talmud.PiousWithThornsAndGlass
open Catalog

def paragraph16 : List String := ["ת\"ר", "חסידים", "הראשונים", "היו", "מצניעים", "קוצותיהם", "וזכוכיותיהם", "בתוך", "שדותיהן", "ומעמיקים", "להן", "ג'", "טפחים", "כדי", "שלא", "יעכב", "המחרישה"]
def paragraph17 : List String := ["רב", "ששת", "שדי", "להו", "בנורא", "רבא", "שדי", "להו", "בדגלת"]
def paragraph18 : List String := ["אמר", "רב", "יהודה", "האי", "מאן", "דבעי", "למהוי", "חסידא", "לקיים", "מילי", "דנזיקין", "רבא", "אמר", "מילי", "דאבות", "ואמרי", "לה", "מילי", "דברכות:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev clearOfPlow (depth : Nat) : Bool := decide (3 ≤ depth)
abbrev counsel (ravaView altVersion : Bool) : Nat := if !ravaView then 0 else if altVersion then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 17).take 4 = ["רב", "ששת", "שדי", "להו"]) else
  if p = «rava» then decide ((words.drop 22).take 3 = ["רבא", "שדי", "להו"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 26).take 4 = ["אמר", "רב", "יהודה", "האי"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 13).take 4 = ["כדי", "שלא", "יעכב", "המחרישה"]) ∧
    (clearOfPlow 3 = true ∧ clearOfPlow 2 = false ∧ (clearOfPlow d = true ↔ 3 ≤ d)) := by
  refine ⟨by decide, ?_⟩
  simp [clearOfPlow]

theorem consequence (a : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 34).take 3 = ["לקיים", "מילי", "דנזיקין"]) ∧
    (counsel false a = 0 ∧ counsel true false = 1 ∧ counsel true true = 2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PiousWithThornsAndGlass
