import VerifiedTalmud.Catalog
/-! 25b:13. The number is the position in the list of six deaths. Rabbi Yosei, Rabbi Ya’akov and Rabbi Ḥiyya, the second, third and fifth, are not linked to catalog entries because each name has several bearers. Rabbi Asi is fourth, with the uprooted trees, and Rabbi Menaḥem son of Rabbi Yosei is sixth and last, with the statues. -/
namespace Talmud.SignsAtTheDeathOfSages
open Catalog

def words : List String := ["כי", "נח", "נפשיה", "דרבי", "אבהו", "אחיתו", "עמודי", "דקסרי", "מיא", "דרבי", "יוסי", "שפעו", "מרזבי", "דציפורי", "דמא", "דרבי", "יעקב", "אתחמיאו", "כוכבי", "ביממא", "דר'", "אסי", "איעקרו", "כל", "אילניא", "דר'", "חייא", "נחיתו", "כיפי", "דנורא", "מרקיעא", "דר'", "מנחם", "ברבי", "יוסי", "אישתעו", "צלמנייא", "והוו", "למחלצייא"]

def place (p : Person) : Nat := if p = «rabbi-abahu» then 1 else if p = «rabbi-assi» then 4 else if p = «rabbi-menahem-b-r-yose» then 6 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 3).take 3 = ["דרבי", "אבהו", "אחיתו"]) else
  if p = «rabbi-assi» then decide ((words.drop 20).take 3 = ["דר'", "אסי", "איעקרו"]) else
  if p = «rabbi-menahem-b-r-yose» then decide ((words.drop 31).take 4 = ["דר'", "מנחם", "ברבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 5).take 4 = ["אחיתו", "עמודי", "דקסרי", "מיא"]) ∧
    (place «rabbi-abahu» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 20).take 5 = ["דר'", "אסי", "איעקרו", "כל", "אילניא"] ∧
     (words.drop 31).take 6 = ["דר'", "מנחם", "ברבי", "יוסי", "אישתעו", "צלמנייא"]) ∧
    (place «rabbi-assi» = 4 ∧ place «rabbi-menahem-b-r-yose» = 6 ∧ place «rabbi-abahu» < place «rabbi-assi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SignsAtTheDeathOfSages
