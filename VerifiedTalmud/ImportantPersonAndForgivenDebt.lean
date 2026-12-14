import VerifiedTalmud.Catalog
/-! 86a:2–3. The flags mark a relative and an important person. He first relied on the verse about one’s own flesh and then held that an important person is different. Shmuel rules the forgiveness effective. Rav Huna son of Rav Yehoshua’s advice to the buyer is not modeled. -/
namespace Talmud.ImportantPersonAndForgivenDebt
open Catalog

def paragraph2 : List String := ["אמר", "רב", "נחמן", "עשינו", "עצמינו", "כעורכי", "הדיינין", "מעיקרא", "מאי", "סבר", "ולבסוף", "מאי", "סבר", "מעיקרא", "סבר", "(ישעיהו", "נח,", "ז)", "ומבשרך", "לא", "תתעלם", "ולבסוף", "סבר", "אדם", "חשוב", "שאני:"]
def paragraph3 : List String := ["גופא", "אמר", "שמואל", "המוכר", "שטר", "חוב", "לחבירו", "וחזר", "ומחלו", "מחול", "ואפי'", "יורש", "מוחל", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "ואי", "פקח", "הוא", "מקרקש", "ליה", "זוזי", "וכתב", "ליה", "שטרא", "בשמיה:"]

def words : List String := paragraph2 ++ paragraph3
abbrev advises (relative important : Bool) := relative && !important
abbrev collectible (forgiven : Bool) := !forgiven

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 27).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 41).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 13).take 2 = ["מעיקרא", "סבר"] ∧
     (words.drop 21).take 5 = ["ולבסוף", "סבר", "אדם", "חשוב", "שאני:"]) ∧
    (advises true i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 29).take 7 = ["המוכר", "שטר", "חוב", "לחבירו", "וחזר", "ומחלו", "מחול"]) ∧
    (collectible f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ImportantPersonAndForgivenDebt
