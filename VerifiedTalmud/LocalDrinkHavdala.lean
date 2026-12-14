import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 107a:3–4. The second flag marks beer accepted as the drink of the region, as on his second visit. Count the three inferences listed in the following lines once each. -/
namespace Talmud.LocalDrinkHavdala
open Catalog

def paragraph3 : List String := ["אמרי", "ליה", "מר", "ינוקא", "ומר", "קשישא", "בריה", "דרב", "חסדא", "לרב", "אשי", "זימנא", "חדא", "איקלע", "אמימר", "לאתרין", "ולא", "הוה", "לן", "חמרא", "אייתינא", "ליה", "שיכרא", "ולא", "אבדיל", "ובת", "טוות", "למחר", "טרחנא", "ואייתינא", "ליה", "חמרא", "ואבדיל", "וטעים", "מידי", "לשנה", "תו", "איקלע", "לאתרין", "לא", "הוה", "לן", "חמרא", "אייתינא", "שיכרא", "אמר", "אי", "הכי", "חמר", "מדינה", "הוא", "אבדיל", "וטעים", "מידי"]
def paragraph4 : List String := ["שמע", "מינה", "תלת", "ש\"מ", "המבדיל", "בתפלה", "צריך", "שיבדיל", "על", "הכוס", "ושמע", "מינה", "אסור", "לו", "לאדם", "שיאכל", "קודם", "שיבדיל", "ושמע", "מינה", "מי", "שלא", "הבדיל", "במוצ\"ש", "מבדיל", "והולך", "כל", "השבת", "כולו"]

def words : List String := paragraph3 ++ paragraph4
abbrev havdala (wine localDrink : Bool) := wine || localDrink

def inPassage (p : Person) : Bool :=
  if p = «mar-yanuka» then decide ((words.drop 2).take 2 = ["מר", "ינוקא"]) else
  if p = «mar-keshisha-son-of-rav-hisda» then decide ((words.drop 4).take 2 = ["ומר", "קשישא"]) else
  if p = «rav-chisda» then decide ((words.drop 8).take 1 = ["חסדא"]) else
  if p = «rav-ashi» then decide ((words.drop 10).take 1 = ["אשי"]) else
  if p = «amemar» then decide ((words.drop 14).take 1 = ["אמימר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «mar-yanuka» = true ∧
     inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 46).take 8 = ["אי", "הכי", "חמר", "מדינה", "הוא", "אבדיל", "וטעים", "מידי"]) ∧
    (havdala false l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «mar-yanuka» = true ∧
     inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 54).take 3 = ["שמע", "מינה", "תלת"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LocalDrinkHavdala
