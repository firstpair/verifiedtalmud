import VerifiedTalmud.Catalog
/-! 3b:12–13. The first flag marks visible cracks, as in Rav Ashi’s town; then the order does not matter. Either there were cracks or a king does not retract, as Shmuel says; without either, Rav Hisda’s rule forbids razing first. -/
namespace Talmud.RazingBeforeRebuilding
open Catalog

def paragraph12 : List String := ["ולא", "אמרן", "אלא", "דלא", "חזי", "בה", "תיוהא", "אבל", "חזי", "בה", "תיוהא", "סתרי", "ובני", "כי", "הא", "דרב", "אשי", "חזא", "בה", "תיוהא", "בכנישתא", "דמתא", "מחסיא", "סתריה", "ועייל", "לפורייה", "להתם", "ולא", "אפקיה", "עד", "דמתקין", "ליה", "שפיכי"]
def paragraph13 : List String := ["ובבא", "בן", "בוטא", "היכי", "אסביה", "ליה", "עצה", "להורדוס", "למיסתריה", "לבית", "המקדש", "והאמר", "רב", "חסדא", "לא", "ליסתור", "איניש", "בי", "כנישתא", "עד", "דבני", "בי", "כנישתא", "אחריתא", "אי", "בעית", "אימא", "תיוהא", "חזא", "ביה", "איבעית", "אימא", "מלכותא", "שאני", "דלא", "הדרא", "ביה", "דאמר", "שמואל", "אי", "אמר", "מלכותא", "עקרנא", "טורי", "עקר", "טורי", "ולא", "הדר", "ביה"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayRazeFirst (cracksSeen government : Bool) := cracksSeen || government

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 15).take 2 = ["דרב", "אשי"]) else
  if p = «bava-b-buta» then decide ((words.drop 33).take 3 = ["ובבא", "בן", "בוטא"]) else
  if p = «herod» then decide ((words.drop 39).take 2 = ["עצה", "להורדוס"]) else
  if p = «rav-chisda» then decide ((words.drop 44).take 3 = ["והאמר", "רב", "חסדא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 70).take 2 = ["דאמר", "שמואל"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «bava-b-buta» = true ∧
     inPassage «herod» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 7 = ["כי", "הא", "דרב", "אשי", "חזא", "בה", "תיוהא"]) ∧
    (mayRazeFirst true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «bava-b-buta» = true ∧
     inPassage «herod» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 72).take 7 = ["אי", "אמר", "מלכותא", "עקרנא", "טורי", "עקר", "טורי"]) ∧
    (mayRazeFirst c true = true ∧ mayRazeFirst false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RazingBeforeRebuilding
