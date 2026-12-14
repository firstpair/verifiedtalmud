import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 32a:12–13. The first flag is the presumption that an agent carries out his agency. With the agent presumption set aside, the reliance stands only on the presumption that a ḥaver lets nothing untithed leave his hand. -/
namespace Talmud.PresumptionAboutAHaver
open Catalog

def paragraph12 : List String := ["עד", "כאן", "לא", "פליגי", "אלא", "דמר", "סבר", "נחשדו", "ומר", "סבר", "לא", "נחשדו", "אבל", "כולי", "עלמא", "חזקה", "שליח", "עושה", "שליחותו"]
def paragraph13 : List String := ["ורב", "נחמן", "התם", "כדרב", "חנינא", "חוזאה", "דאמר", "רב", "חנינא", "חוזאה", "חזקה", "הוא", "על", "חבר", "שאינו", "מוציא", "דבר", "שאינו", "מתוקן", "מתחת", "ידו"]

def words : List String := paragraph12 ++ paragraph13
abbrev reliedOn (agentPresumption haverPresumption : Bool) := agentPresumption || haverPresumption

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 19).take 2 = ["ורב", "נחמן"]) else
  if p = «rav-hanina-of-hozaa» then decide ((words.drop 23).take 2 = ["חנינא", "חוזאה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-hanina-of-hozaa» = true ∧
     (words.drop 12).take 7 = ["אבל", "כולי", "עלמא", "חזקה", "שליח", "עושה", "שליחותו"]) ∧
    (reliedOn true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-hanina-of-hozaa» = true ∧
     (words.drop 29).take 11 = ["חזקה", "הוא", "על", "חבר", "שאינו", "מוציא", "דבר", "שאינו", "מתוקן", "מתחת", "ידו"]) ∧
    (reliedOn false h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PresumptionAboutAHaver
