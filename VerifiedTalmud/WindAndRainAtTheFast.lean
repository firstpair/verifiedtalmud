import VerifiedTalmud.Catalog
/-! 24a:15–16. The first flag marks a decreed fast, the second a prayer leader saying “who makes the wind blow” and “who brings down the rain”. The fast alone brought no rain; when Ilfa (some say Rabbi Ilfi) said the words, the wind blew and rain came. The same: after a fast without rain the prayer leader said the words and the rain came. -/
namespace Talmud.WindAndRainAtTheFast
open Catalog

def paragraph15 : List String := ["רבי", "גזר", "תעניתא", "ולא", "אתא", "מיטרא", "נחית", "קמיה", "אילפא", "ואמרי", "לה", "רבי", "אילפי", "אמר", "משיב", "הרוח", "ונשא", "זיקא", "מוריד", "הגשם", "ואתא", "מיטרא", "אמר", "ליה", "מאי", "עובדך", "אמר", "ליה", "דיירנא", "בקוסטא", "דחיקא", "דלית", "ביה", "חמרא", "לקידושא", "ואבדלתא", "טרחנא", "ואתינא", "חמרא", "לקידושא", "ואבדלתא", "ומפיקנא", "להו", "ידי", "חובתייהו"]
def paragraph16 : List String := ["רב", "איקלע", "לההוא", "אתרא", "גזר", "תעניתא", "ולא", "אתא", "מיטרא", "נחית", "קמיה", "שליחא", "דצבורא", "אמר", "משיב", "הרוח", "ונשב", "זיקא", "אמר", "מוריד", "הגשם", "ואתא", "מיטרא", "אמר", "ליה", "מאי", "עובדך", "אמר", "ליה", "מיקרי", "דרדקי", "אנא", "ומקרינא", "לבני", "עניי", "כבני", "עתירי", "וכל", "דלא", "אפשר", "ליה", "לא", "שקלינא", "מיניה", "מידי", "ואית", "לי", "פירא", "דכוורי", "וכל", "מאן", "דפשע", "משחדינא", "ליה", "מינייהו", "ומסדרינן", "ליה", "ומפייסינן", "ליה", "עד", "דאתי", "וקרי"]

def words : List String := paragraph15 ++ paragraph16
abbrev rainCame (fastDecreed leaderSaidWind : Bool) := leaderSaidWind

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["רבי", "גזר"]) else
  if p = «ilfa» then decide ((words.drop 8).take 1 = ["אילפא"]) else
  if p = «rav» then decide ((words.drop 45).take 2 = ["רב", "איקלע"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «ilfa» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["רבי", "גזר", "תעניתא", "ולא", "אתא", "מיטרא"]) ∧
    (rainCame true false = false ∧ rainCame f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f w : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «ilfa» = true ∧
     inPassage «rav» = true ∧
     (words.drop 49).take 9 = ["גזר", "תעניתא", "ולא", "אתא", "מיטרא", "נחית", "קמיה", "שליחא", "דצבורא"]) ∧
    (rainCame f w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

end Talmud.WindAndRainAtTheFast
