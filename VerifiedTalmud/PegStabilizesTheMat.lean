import VerifiedTalmud.Catalog
/-! 8a:15. Rav Ḥisda objects that the wind can move the mat. Under Shmuel’s side-post reading a peg removes that defect even for a loose mat. The model grants stability once fastened. Rav’s reading of the bent alley still calls for a doorway. -/
namespace Talmud.PegStabilizesTheMat
open Catalog

def words : List String := ["ואי", "נעיץ", "ביה", "סיכתא", "וחבריה", "חבריה:"]

def context8ap14 : List String := ["ההוא", "מבוי", "עקום", "דהוה", "בסורא", "כרוך", "בודיא", "אותיבו", "ביה", "בעקמומיתיה", "אמר", "רב", "חסדא", "הא", "לא", "כרב", "ולא", "כשמואל", "לרב", "דאמר", "תורתו", "כמפולש", "צורת", "הפתח", "בעי", "לשמואל", "דאמר", "תורתו", "כסתום", "הני", "מילי", "לחי", "מעליא", "אבל", "האי", "כיון", "דנשיב", "ביה", "זיקא", "ושדי", "ליה", "לא", "כלום", "הוא"]
def usablePost (ravView pegged windproof : Bool) := !ravView && (pegged || windproof)
def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context8ap14.drop 10).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rav» then decide ((context8ap14.drop 18).take 2 = ["לרב", "דאמר"]) else
  if p = «shmuel-(amora)» then decide ((context8ap14.drop 25).take 2 = ["לשמואל", "דאמר"]) else
  false

theorem textualCase (peg : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["ואי", "נעיץ", "ביה", "סיכתא"]) ∧
    (usablePost false peg false = true ↔ peg = true) := by
  refine ⟨by decide, ?_⟩
  cases peg <;> decide

theorem consequence (ravView stable : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 2 = ["וחבריה", "חבריה:"]) ∧
    (usablePost ravView true stable = true ↔ ravView = false) := by
  refine ⟨by decide, ?_⟩
  cases ravView <;> cases stable <;> decide

end Talmud.PegStabilizesTheMat
