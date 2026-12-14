import VerifiedTalmud.Catalog
/-! 157a:1–2. The flags mark wood set aside for fear of monetary loss (cedars and pines) and that Rabbi Shimon’s view is followed. Such wood is forbidden even for Rabbi Shimon; otherwise only those who reject his view forbid it. Rabbi Shimon of the Mishnah is Rabbi Shimon bar Yoḥai; Rabbi Yoḥanan assigns the beams ruling to Rabbi Yosei bar Yehuda. The flags mark animals kept at home and animals that graze in the desert. Only home animals may be watered and slaughtered. -/
namespace Talmud.CostlyCedarsAndDesertAnimals
open Catalog

def paragraph1 : List String := ["אין", "מבקעין", "עצים", "מן", "הקורות", "ולא", "מן", "הקורה", "שנשברה", "ביו\"ט", "רבי", "יוחנן", "ההוא", "כרבי", "יוסי", "בר", "יהודה", "מתני", "לה", "תא", "שמע", "מתחילין", "בערימת", "התבן", "אבל", "לא", "בעצים", "שבמוקצה", "התם", "בארזי", "ואשוחי", "דמוקצה", "מחמת", "חסרון", "כיס", "אפילו", "רבי", "שמעון", "מודה"]
def paragraph2 : List String := ["ת\"ש", "אין", "משקין", "ושוחטין", "את", "המדבריות", "אבל", "משקין", "ושוחטין", "את", "הבייתות"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden (costlyWood shimonView : Bool) : Bool := costlyWood || !shimonView
abbrev mayWaterAndSlaughter (domestic desert : Bool) : Bool := domestic && !desert

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 3 = ["רבי", "יוחנן", "ההוא"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 13).take 4 = ["כרבי", "יוסי", "בר", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 35).take 4 = ["אפילו", "רבי", "שמעון", "מודה"]) else
  false

theorem textualCase (c s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 29).take 5 = ["בארזי", "ואשוחי", "דמוקצה", "מחמת", "חסרון"]) ∧
    (forbidden c s = false ↔ c = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem consequence (h d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 45).take 5 = ["אבל", "משקין", "ושוחטין", "את", "הבייתות"]) ∧
    (mayWaterAndSlaughter h d = true ↔ h = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

end Talmud.CostlyCedarsAndDesertAnimals
