import VerifiedTalmud.Catalog
/-! 8b:16–17. Rav reads the top row and the one beneath it. The paragraph says Rabbi Ḥiyya taught in accordance with Rav. The paragraph rules like Shmuel, who reads the top row and the one behind it. Rabbi Ḥiyya’s support therefore lies with the other side. -/
namespace Talmud.CellarRowsRuling
open Catalog

def paragraph16 : List String := ["בית", "הלל", "אומרים", "שתי", "שורות", "החיצונות", "שהן", "העליונות:", "אמר", "רב", "עליונה", "ושלמטה", "הימנה", "ושמואל", "אמר", "עליונה", "ושלפנים", "הימנה", "מאי", "טעמא", "דרב", "דייק", "חיצונות", "והא", "עליונות", "קתני", "למעוטי", "תתאי", "דתתייתא"]
def paragraph17 : List String := ["ושמואל", "אמר", "עליונה", "ושלפנים", "הימנה", "מאי", "טעמא", "דייק", "עליונות", "והא", "חיצונה", "קתני", "למעוטי", "גוייאתא", "דגוייאתא", "רבי", "חייא", "תני", "כוותיה", "דרב", "וכולהו", "תנאי", "תנו", "כוותיה", "דשמואל", "והלכתא", "כוותיה", "דשמואל:"]

def words : List String := paragraph16 ++ paragraph17
abbrev taughtLike (p : Person) : Option Person := if p = «rabbi-chiyya» then some «rav» else none
abbrev halakha : Person := «shmuel-(amora)»

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 2 = ["אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 2 = ["ושמואל", "אמר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 44).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 8).take 5 = ["אמר", "רב", "עליונה", "ושלמטה", "הימנה"] ∧
     (words.drop 44).take 5 = ["רבי", "חייא", "תני", "כוותיה", "דרב"]) ∧
    (taughtLike «rabbi-chiyya» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 49).take 8 = ["וכולהו", "תנאי", "תנו", "כוותיה", "דשמואל", "והלכתא", "כוותיה", "דשמואל:"]) ∧
    (halakha = «shmuel-(amora)» ∧ taughtLike «rabbi-chiyya» ≠ some halakha) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CellarRowsRuling
