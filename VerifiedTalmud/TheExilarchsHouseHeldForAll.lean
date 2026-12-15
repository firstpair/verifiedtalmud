import VerifiedTalmud.Catalog
/-! 54b:21. The flags mark the power to protest and actually protesting. Rav Pappa: their authority reaches everyone, so failing to protest makes them answerable. The elders are judged with the princes who sinned, for not protesting. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.TheExilarchsHouseHeldForAll
open Catalog

def words : List String := ["אמר", "רב", "פפא", "והני", "דבי", "ריש", "גלותא", "נתפסו", "על", "כולי", "עלמא", "כי", "הא", "דאמר", "רבי", "חנינא", "מאי", "דכתיב", "(ישעיהו", "ג,", "יד)", "ה'", "במשפט", "יבא", "עם", "זקני", "עמו", "ושריו", "אם", "שרים", "חטאו"]

abbrev heldResponsible (couldProtest protested : Bool) : Bool := couldProtest && !protested

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 14).take 2 = ["רבי", "חנינא"]) else
  false

theorem textualCase (c p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 3).take 8 = ["והני", "דבי", "ריש", "גלותא", "נתפסו", "על", "כולי", "עלמא"]) ∧
    (heldResponsible true false = true ∧ heldResponsible c true = false ∧ heldResponsible false p = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 21).take 10 = ["ה'", "במשפט", "יבא", "עם", "זקני", "עמו", "ושריו", "אם", "שרים", "חטאו"]) ∧
    (heldResponsible true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheExilarchsHouseHeldForAll
