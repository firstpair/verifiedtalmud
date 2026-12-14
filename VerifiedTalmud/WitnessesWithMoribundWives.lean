import VerifiedTalmud.Catalog
/-! 37b:2. The first flag marks the second set related to each other through their wives and the second that the wives are still alive. At the first set’s denial the second set was unfit. One might presume most of the moribund die, but for now they are alive; so the relation holds. -/
namespace Talmud.WitnessesWithMoribundWives
open Catalog

def words : List String := ["אמר", "רבינא", "הכא", "במאי", "עסקינן", "כגון", "שהיתה", "שניה", "בשעת", "כפירת", "הראשונה", "קרובין", "בנשותיהן", "ונשותיהן", "גוססות", "מהו", "דתימא", "רוב", "גוססין", "למיתה", "קמ\"ל", "השתא", "מיהת", "חיי", "נינהו", "ולא", "שכיבי"]

abbrev unfitNow (relatedByWives wivesAlive : Bool) := relatedByWives && wivesAlive

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 5).take 8 = ["כגון", "שהיתה", "שניה", "בשעת", "כפירת", "הראשונה", "קרובין", "בנשותיהן"]) ∧
    (unfitNow true true = true ∧ unfitNow false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 21).take 6 = ["השתא", "מיהת", "חיי", "נינהו", "ולא", "שכיבי"]) ∧
    (unfitNow r true = r ∧ unfitNow r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WitnessesWithMoribundWives
