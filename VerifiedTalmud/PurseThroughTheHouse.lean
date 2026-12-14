import VerifiedTalmud.Catalog
/-! 12a:3–4. The first flag marks an object that will come to rest in the house. The second marks the view that airspace counts as resting. The first flag marks that he could catch them. The second marks a gift, where Rabbi Abba bar Kahana accepted that reaching them is not needed. Ravina is taken as the first of that name because he addresses Rava. -/
namespace Talmud.PurseThroughTheHouse
open Catalog

def paragraph3 : List String := ["בעי", "רבא", "זרק", "ארנקי", "בפתח", "זה", "ויצא", "בפתח", "אחר", "מהו", "אויר", "שאין", "סופו", "לנוח", "כמונח", "דמי", "או", "לא"]
def paragraph4 : List String := ["אמר", "ליה", "רב", "פפא", "לרבא", "ואמרי", "לה", "רב", "אדא", "בר", "מתנה", "לרבא", "ואמרי", "לה", "רבינא", "לרבא", "לאו", "היינו", "מתניתין", "ראה", "אותן", "רצין", "אחר", "המציאה", "ואמר", "רבי", "ירמיה", "אמר", "רבי", "יוחנן", "והוא", "שרץ", "אחריהן", "ומגיען", "ובעי", "רבי", "ירמיה", "במתנה", "היאך", "וקבלה", "מיניה", "רבי", "אבא", "בר", "כהנא", "במתנה", "אף", "על", "פי", "שרץ", "אחריהן", "ואין", "מגיען"]

def words : List String := paragraph3 ++ paragraph4
abbrev acquires (willRest airCounts : Bool) := willRest || airCounts
abbrev fieldAcquires (canReach gift : Bool) := canReach || gift

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 20).take 2 = ["רב", "פפא"]) else
  if p = «rav-adda-b-matna» then decide ((words.drop 25).take 4 = ["רב", "אדא", "בר", "מתנה"]) else
  if p = «ravina-(i)» then decide ((words.drop 32).take 1 = ["רבינא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 43).take 2 = ["רבי", "ירמיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 46).take 2 = ["רבי", "יוחנן"]) else
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 59).take 4 = ["רבי", "אבא", "בר", "כהנא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     (words.drop 10).take 8 = ["אויר", "שאין", "סופו", "לנוח", "כמונח", "דמי", "או", "לא"]) ∧
    (acquires false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     (words.drop 48).take 4 = ["והוא", "שרץ", "אחריהן", "ומגיען"] ∧
     (words.drop 63).take 8 = ["במתנה", "אף", "על", "פי", "שרץ", "אחריהן", "ואין", "מגיען"]) ∧
    (fieldAcquires r g = false ↔ r = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases g <;> decide

end Talmud.PurseThroughTheHouse
