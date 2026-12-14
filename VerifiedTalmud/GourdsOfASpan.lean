import VerifiedTalmud.Catalog
/-! 64a:4–6. Take a cubit as two spans, the usual reckoning. The seller promises the larger gourds for the price of the smaller. Rav’s ruling, as explained to Rav Kahana, depends only on whether the larger gourds exist at the time. Rav Kahana is not named in the model because several sages bear the name. -/
namespace Talmud.GourdsOfASpan
open Catalog

def paragraph4 : List String := ["אמר", "רב", "כהנא", "הוה", "יתיבנא", "בשילהי", "פרקי", "דרב", "ושמעית", "דקאמר", "קרי", "קרי", "ולא", "ידענא", "מאי", "קאמר", "בתר", "דקם", "רב", "אמרי", "להו", "מאי", "קרי", "קרי", "דקאמר", "רב"]
def paragraph5 : List String := ["אמרו", "לי", "הכי", "קאמר", "רב", "האי", "מאן", "דיהיב", "זוזי", "לגינאה", "אקרי", "וקא", "אזלי", "עשרה", "קרי", "בני", "זרתא", "וא\"ל", "יהבינא", "לך", "בני", "גרמידא", "איתנהו", "שרי", "ליתנהו", "אסור"]
def paragraph6 : List String := ["פשיטא", "מהו", "דתימא", "כיון", "דממילא", "קא", "רבו", "שפיר", "דמי", "קמ\"ל"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev permitted (exist _growByThemselves : Bool) := exist

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 24).take 2 = ["דקאמר", "רב"]) else
  false

theorem textualCase (z g : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 39).take 4 = ["עשרה", "קרי", "בני", "זרתא"] ∧
     (words.drop 44).take 4 = ["יהבינא", "לך", "בני", "גרמידא"]) ∧
    (z = 1 → g = 2 * z → z < g) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 53).take 8 = ["מהו", "דתימא", "כיון", "דממילא", "קא", "רבו", "שפיר", "דמי"]) ∧
    (permitted false g = false ∧ permitted true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GourdsOfASpan
