import VerifiedTalmud.Catalog
/-! 84b:1–2. Rav Ḥisda reads the word for flocks as “they enrich their owners.” Only in a metal vessel, with nothing added to it, and when it was never boiled. -/
namespace Talmud.SheepEnrichLukewarmCup
open Catalog

def paragraph1 : List String := ["הרוצה", "שיתעשר", "יעסוק", "בבהמה", "דקה", "אמר", "רב", "חסדא", "מאי", "דכתיב", "(דברים", "ז,", "יג)", "ועשתרות", "צאנך", "שמעשרות", "את", "בעליהן"]
def paragraph2 : List String := ["ואמר", "רבי", "יוחנן", "כסא", "דחרשין", "ולא", "כסא", "דפושרין", "והני", "מילי", "בכלי", "מתכות", "אבל", "בכלי", "חרש", "לית", "לן", "בה", "ובכלי", "מתכות", "נמי", "לא", "אמרן", "אלא", "דלא", "שדי", "בהו", "ציביא", "אבל", "שדי", "בהו", "ציביא", "לית", "לן", "בה", "וכי", "לא", "שדי", "בהו", "ציביא", "נמי", "לא", "אמרן", "אלא", "דלא", "ציץ", "אבל", "ציץ", "לית", "לן", "בה"]

def words : List String := paragraph1 ++ paragraph2
abbrev prospers (wantsWealth smallCattle : Bool) := wantsWealth && smallCattle
abbrev harmful (metal spiced boiled : Bool) := metal && !spiced && !boiled

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 5).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 3 = ["ואמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (w c : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["הרוצה", "שיתעשר", "יעסוק", "בבהמה", "דקה"] ∧
     (words.drop 15).take 3 = ["שמעשרות", "את", "בעליהן"]) ∧
    (prospers w c = true ↔ w = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

theorem consequence (m s b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 10 = ["והני", "מילי", "בכלי", "מתכות", "אבל", "בכלי", "חרש", "לית", "לן", "בה"] ∧
     (words.drop 46).take 7 = ["אבל", "שדי", "בהו", "ציביא", "לית", "לן", "בה"] ∧
     (words.drop 64).take 5 = ["אבל", "ציץ", "לית", "לן", "בה"]) ∧
    (harmful m s b = true ↔ m = true ∧ s = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> cases b <;> decide

end Talmud.SheepEnrichLukewarmCup
