import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 58a:5–6. Both flags are needed: the cloak is folded and it lies on his shoulders. The second flag is whether the people of the Exilarch’s house are particular with the wearer. -/
namespace Talmud.SealedCloaksOfTheExilarchsHouse
open Catalog

def paragraph5 : List String := ["דילמא", "מיפסק", "ומירתת", "ומיקפל", "ליה", "ומחית", "ליה", "אכתפיה", "כדרב", "יצחק", "בר", "יוסף", "דא\"ר", "יצחק", "בר", "יוסף", "א\"ר", "יוחנן", "היוצא", "בטלית", "מקופלת", "ומונחת", "לו", "על", "כתפיו", "בשבת", "חייב", "חטאת"]
def paragraph6 : List String := ["וכי", "הא", "דא\"ל", "שמואל", "לרב", "חיננא", "בר", "שילא", "כולהו", "רבנן", "דבי", "ריש", "גלותא", "לא", "ליפקו", "בסרבלי", "חתימי", "לבר", "מינך", "דלא", "קפדי", "עליך", "דבי", "ריש", "גלותא:"]

def words : List String := paragraph5 ++ paragraph6
abbrev liable (folded onShoulders : Bool) := folded && onShoulders
abbrev mayGoOut (sealedCloak housePeopleParticular : Bool) := !(sealedCloak && housePeopleParticular)

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 9).take 3 = ["יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 1 = ["יוחנן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 31).take 1 = ["שמואל"]) else
  if p = «rav-hinnana-b-sheila» then decide ((words.drop 33).take 3 = ["חיננא", "בר", "שילא"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-hinnana-b-sheila» = true ∧
     (words.drop 18).take 10 = ["היוצא", "בטלית", "מקופלת", "ומונחת", "לו", "על", "כתפיו", "בשבת", "חייב", "חטאת"]) ∧
    (liable f s = true ↔ (f = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-hinnana-b-sheila» = true ∧
     (words.drop 45).take 7 = ["לבר", "מינך", "דלא", "קפדי", "עליך", "דבי", "ריש"]) ∧
    (mayGoOut true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SealedCloaksOfTheExilarchsHouse
