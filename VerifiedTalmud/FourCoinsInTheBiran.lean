import VerifiedTalmud.Catalog
/-! 24b:5. The discussion of Rav Yehuda’s instruction to announce the four coins assigns different roles to damming and dredging. The two local replies concern the possible owner and the prospect of recovery respectively. Both explanations are available together only with both facts. In this reconstruction, removing the dredging premise removes the stated reason for expecting recovery without changing the inference from the dam about the possible owner. -/
namespace Talmud.FourCoinsInTheBiran
open Catalog

def words : List String := ["ההוא", "גברא", "דאשכח", "ארבעה", "זוזי", "דציירי", "בסדינא", "ושדו", "בנהר", "בירן", "אתא", "לקמיה", "דרב", "יהודה", "א\"ל", "זיל", "אכריז", "והא", "זוטו", "של", "ים", "הוא", "שאני", "נהר", "בירן", "כיון", "דמתקיל", "לא", "מיאש", "והא", "רובא", "כנענים", "נינהו", "ש\"מ", "אין", "הלכה", "כר\"ש", "בן", "אלעזר", "אפי'", "ברוב", "כנענים", "שאני", "נהר", "בירן", "דישראל", "סכרו", "ליה", "וישראל", "כרו", "ליה", "כיון", "דישראל", "סכרו", "ליה", "אימור", "מישראל", "נפל", "וכיון", "דישראל", "כרו", "ליה", "לא", "מיאש"]

def localReply (dam dredge : Bool) := (dam,dredge)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 13).take 1 = ["יהודה"]) else
  false

theorem textualCase (d r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 45).take 6 = ["דישראל", "סכרו", "ליה", "וישראל", "כרו", "ליה"] ∧
     (words.drop 55).take 3 = ["אימור", "מישראל", "נפל"] ∧
     (words.drop 27).take 2 = ["לא", "מיאש"]) ∧
    (localReply d r = (true,true) ↔ d = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 55).take 9 = ["אימור", "מישראל", "נפל", "וכיון", "דישראל", "כרו", "ליה", "לא", "מיאש"]) ∧
    ((localReply d false).1 = (localReply d true).1 ∧ (localReply d false).2 ≠ (localReply d true).2) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FourCoinsInTheBiran
