import VerifiedTalmud.Catalog
/-! 17b:13–14. The text gives four hundred parasangs. Count Rabbi Ḥanina ben Teradyon, his wife and his daughter, one decree each. -/
namespace Talmud.TeradyonThreeDecrees
open Catalog

def paragraph13 : List String := ["ולא", "אשגח", "ביה", "קם", "למימר", "להו", "הוה", "כתיבא", "איגרתא", "דהוה", "כתיב", "מחשיבי", "דמלכות", "לשדורי", "לבי", "קיסר", "ושדרוה", "על", "ידיה", "דההוא", "גברא", "אתא", "אליהו", "פתקיה", "ארבע", "מאה", "פרסי", "אזל", "ולא", "אתא"]
def paragraph14 : List String := ["אתיוהו", "לרבי", "חנינא", "בן", "תרדיון", "אמרו", "ליה", "אמאי", "קא", "עסקת", "באורייתא", "אמר", "להו", "כאשר", "צוני", "ה'", "אלהי", "מיד", "גזרו", "עליו", "לשריפה", "ועל", "אשתו", "להריגה", "ועל", "בתו", "לישב", "בקובה", "של", "זונות", "עליו", "לשריפה", "שהיה"]

def words : List String := paragraph13 ++ paragraph14


def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 22).take 1 = ["אליהו"]) else
  if p = «rabbi-hananyah-b-teradyon» then decide ((words.drop 32).take 3 = ["חנינא", "בן", "תרדיון"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «elijah» = true ∧
     inPassage «rabbi-hananyah-b-teradyon» = true ∧
     (words.drop 23).take 4 = ["פתקיה", "ארבע", "מאה", "פרסי"]) ∧
    (d = 400 → d / 100 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h w d : Nat) :
    (inPassage «elijah» = true ∧
     inPassage «rabbi-hananyah-b-teradyon» = true ∧
     (words.drop 49).take 8 = ["עליו", "לשריפה", "ועל", "אשתו", "להריגה", "ועל", "בתו", "לישב"]) ∧
    (h = 1 → w = 1 → d = 1 → h + w + d = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TeradyonThreeDecrees
