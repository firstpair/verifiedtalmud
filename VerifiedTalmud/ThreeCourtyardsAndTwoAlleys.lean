import VerifiedTalmud.Catalog
/-! 71a:17–19. The flags mark that each of the two courtyards in question is the middle one. A pair that includes the middle courtyard may carry; the two outer ones may not carry with each other. ר"ש of the cited mishna is taken as Rabbi Shimon bar Yochai, by the project’s convention for a mishnaic ר"ש. The flags mark that the case is the three-courtyards mishna and that both parties are outer. There the two outer courtyards are forbidden to each other; here no eiruv is needed at all, so the cases differ. -/
namespace Talmud.ThreeCourtyardsAndTwoAlleys
open Catalog

def paragraph17 : List String := ["ר\"ש", "אומר", "אחד", "זה", "ואחד", "זה", "אין", "צריכין", "לערב:", "ואפילו", "לזה", "ביין", "ולזה", "בשמן", "אמר", "רבה", "הכא", "במאי", "עסקינן", "בחצר", "שבין", "שני", "מבואות", "ור\"ש", "לטעמיה"]
def paragraph18 : List String := ["דתנן", "אמר", "ר\"ש", "למה", "הדבר", "דומה", "לשלש", "חצירות", "הפתוחות", "זו", "לזו", "ופתוחות", "לרה\"ר", "עירבו", "שתים", "החיצונות", "עם", "האמצעית", "היא", "מותרת", "עמהן", "והן", "מותרות", "עמה", "ושתים", "החיצונות", "אסורות", "זו", "עם", "זו"]
def paragraph19 : List String := ["א\"ל", "אביי", "מי", "דמי", "התם", "קתני", "שתים", "החיצונות", "אסורות", "הכא", "קתני", "אין", "צריכין", "לערב", "כלל"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev joinedMayCarry (firstMiddle secondMiddle : Bool) : Bool := firstMiddle || secondMiddle
abbrev outerMayCarry (courtyardsMishna bothOuter : Bool) : Bool := !(courtyardsMishna && bothOuter)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 14).take 3 = ["אמר", "רבה", "הכא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 26).take 3 = ["אמר", "ר\"ש", "למה"]) else
  if p = «abaye» then decide ((words.drop 55).take 3 = ["א\"ל", "אביי", "מי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 38).take 5 = ["עירבו", "שתים", "החיצונות", "עם", "האמצעית"]) ∧
    (joinedMayCarry false false = false ∧ joinedMayCarry true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 59).take 11 = ["התם", "קתני", "שתים", "החיצונות", "אסורות", "הכא", "קתני", "אין", "צריכין", "לערב", "כלל"]) ∧
    (outerMayCarry true true = false ∧ outerMayCarry false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ThreeCourtyardsAndTwoAlleys
