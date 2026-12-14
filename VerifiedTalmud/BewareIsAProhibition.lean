import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36a:20. The flags mark the words “beware”, “lest” and “do not”. Any of them makes the command a prohibition. Rabbi Avin, who cites him, is left unnamed because the catalog cannot settle which Rabbi Avin this is. The flags mark that one curses himself and that the verse says “beware” (Deuteronomy 4:9). With Rabbi Il’a’s rule both make it forbidden. -/
namespace Talmud.BewareIsAProhibition
open Catalog

def words : List String := ["עצמו", "דכתיב", "(דברים", "ד,", "ט)", "רק", "השמר", "לך", "ושמור", "נפשך", "מאד", "כדרבי", "אבין", "אמר", "רבי", "אילעא", "דאמר", "כל", "מקום", "שנאמר", "השמר", "פן", "ואל", "אינו", "אלא", "לא", "תעשה", "וחבירו", "דכתיב", "(ויקרא", "יט,", "יד)", "לא", "תקלל", "חרש:"]

abbrev isProhibition (beware lest notWord : Bool) : Bool := beware || lest || notWord
abbrev cursingSelfForbidden (cursesSelf verseSaysBeware : Bool) : Bool := cursesSelf && verseSaysBeware

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilaa» then decide ((words.drop 15).take 1 = ["אילעא"]) else
  false

theorem textualCase (b l n : Bool) :
    (inPassage «rabbi-ilaa» = true ∧
     (words.drop 17).take 10 = ["כל", "מקום", "שנאמר", "השמר", "פן", "ואל", "אינו", "אלא", "לא", "תעשה"]) ∧
    (isProhibition b l n = true ↔ b = true ∨ l = true ∨ n = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> cases n <;> decide

theorem consequence (c b : Bool) :
    (inPassage «rabbi-ilaa» = true ∧
     (words.drop 5).take 6 = ["רק", "השמר", "לך", "ושמור", "נפשך", "מאד"]) ∧
    (cursingSelfForbidden c b = true ↔ c = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

end Talmud.BewareIsAProhibition
