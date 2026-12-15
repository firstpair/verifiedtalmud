import VerifiedTalmud.Catalog
/-! 107a:6–8. Aspect 0 is an intact vessel, 1 the water’s appearance, 2 its measure. On the first version Ameimar says they are particular about all three. On the second version they are particular about the vessel and the appearance but not the measure; the Gemara then rejects the baraita brought as support. -/
namespace Talmud.ParticularAboutTheMeasure
open Catalog

def paragraph6 : List String := ["אמר", "ליה", "רב", "ששת", "לאמימר", "קפדיתו", "אמנא", "א\"ל", "אין", "אחזותא", "א\"ל", "אין", "אשיעורא", "אמר", "ליה", "אין"]
def paragraph7 : List String := ["איכא", "דאמרי", "הכי", "אמר", "ליה", "אמנא", "ואחזותא", "קפדינן", "אשיעורא", "לא", "קפדינן", "דתניא", "מי", "רביעית", "נוטלין", "לידים", "לאחד", "ואפי'", "לשנים"]
def paragraph8 : List String := ["ולא", "היא", "שאני", "התם", "משום", "דקאתו", "משירי", "טהרה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev particular (aspect : Nat) (firstVersion : Bool) : Bool := firstVersion || decide (aspect < 2)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "רב", "ששת"]) else
  if p = «amemar» then decide ((words.drop 4).take 1 = ["לאמימר"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 12).take 4 = ["אשיעורא", "אמר", "ליה", "אין"]) ∧
    (particular 0 true = true ∧ particular 1 true = true ∧ particular 2 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 21).take 6 = ["אמנא", "ואחזותא", "קפדינן", "אשיעורא", "לא", "קפדינן"]) ∧
    (particular 0 false = true ∧ particular 1 false = true ∧ particular 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ParticularAboutTheMeasure
