import VerifiedTalmud.Catalog
/-! 105a:10–11. The first flag marks acceptance of the school’s teaching, the second the scapegoat; if they accept it, even the scapegoat transmits impurity to food, which they deny. The first flag marks the Rabbis’ view, the second a burned offering; on their view such offerings must contract impurity from elsewhere before they transmit it, so the living scapegoat does not. -/
namespace Talmud.ScapegoatAndWesternSages
open Catalog

def paragraph10 : List String := ["אלא", "לרבנן", "אי", "אית", "להו", "דתנא", "דבי", "רבי", "ישמעאל", "אפילו", "שעיר", "המשתלח", "אי", "לית", "ליה", "אפי'", "פרה", "ופרים", "מנלן"]
def paragraph11 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "אמרי", "במערבא", "צריכין", "הכשר", "טומאה", "ממקום", "אחר"]

def words : List String := paragraph10 ++ paragraph11
abbrev transmitsToFood (followsYishmaelSchool isScapegoat : Bool) := followsYishmaelSchool || !isScapegoat
abbrev needsOutsideImpurity (rabbisView burnedOffering : Bool) := rabbisView && burnedOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 5).take 4 = ["דתנא", "דבי", "רבי", "ישמעאל"]) else
  if p = «rav-dimi» then decide ((words.drop 19).take 4 = ["כי", "אתא", "רב", "דימי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 9).take 3 = ["אפילו", "שעיר", "המשתלח"]) ∧
    (transmitsToFood true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 26).take 5 = ["צריכין", "הכשר", "טומאה", "ממקום", "אחר"]) ∧
    (needsOutsideImpurity true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ScapegoatAndWesternSages
