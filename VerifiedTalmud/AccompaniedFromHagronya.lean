import VerifiedTalmud.Catalog
/-! 46b:18. The first flag selects the version introduced by “some say”, the second marks Bei Keifei as the end point; otherwise it is Bei Dura. The two versions give different end points: Bei Keifei or Bei Dura. -/
namespace Talmud.AccompaniedFromHagronya
open Catalog

def words : List String := ["רב", "מרדכי", "אלויה", "לרב", "אשי", "מהגרוניא", "ועד", "בי", "כיפי", "ואמרי", "לה", "עד", "בי", "דורא"]

abbrev reached (secondVersion atKeifei : Bool) : Bool := if secondVersion then !atKeifei else atKeifei

def inPassage (p : Person) : Bool :=
  if p = «rav-mordekhai» then decide ((words.drop 0).take 3 = ["רב", "מרדכי", "אלויה"]) else
  if p = «rav-ashi» then decide ((words.drop 3).take 3 = ["לרב", "אשי", "מהגרוניא"]) else
  false

theorem textualCase  :
    (inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 6 = ["רב", "מרדכי", "אלויה", "לרב", "אשי", "מהגרוניא"]) ∧
    (reached false true = true ∧ reached false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v k : Bool) :
    (inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 9).take 5 = ["ואמרי", "לה", "עד", "בי", "דורא"]) ∧
    (reached v k = true ↔ (v = true ↔ k = false)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases k <;> decide

end Talmud.AccompaniedFromHagronya
