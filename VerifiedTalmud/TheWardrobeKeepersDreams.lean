import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 56a:19. Number the three reports in order. False records that the interpreter gave no explanation. Bar Haddaya interprets the whole-hand dream as damage to all the silk. The guard then calls attention to the earlier silence. -/
namespace Talmud.TheWardrobeKeepersDreams
open Catalog

def words : List String := ["קם", "גלי", "לבי", "רומאי", "אזל", "יתיב", "אפתחא", "דריש", "טורזינא", "דמלכא", "ריש", "טורזינא", "חזא", "חלמא", "א\"ל", "חזאי", "חלמא", "דעייל", "מחטא", "באצבעתי", "א\"ל", "הב", "לי", "זוזא", "ולא", "יהב", "ליה", "לא", "א\"ל", "ולא", "מידי", "א\"ל", "חזאי", "דנפל", "תכלא", "בתרתין", "אצבעתי", "א\"ל", "הב", "לי", "זוזא", "ולא", "יהב", "ליה", "ולא", "א\"ל", "א\"ל", "חזאי", "דנפל", "תכלא", "בכולה", "ידא", "א\"ל", "נפל", "תכלא", "בכולהו", "שיראי", "שמעי", "בי", "מלכא", "ואתיוה", "לריש", "טורזינא", "קא", "קטלי", "ליה", "א\"ל", "אנא", "אמאי", "אייתו", "להאי", "דהוה", "ידע", "ולא", "אמר", "אייתוהו", "לבר", "הדיא", "אמרי", "ליה", "אמטו", "זוזא", "דידך", "חרבו"]

abbrev reports557 : List (Nat × Bool) := [(1,false),(2,false),(3,true)]

def inPassage (p : Person) : Bool :=
  if p = «bar-hedya» then decide ((words.drop 76).take 2 = ["לבר", "הדיא"]) else
  false

theorem textualCase  :
    (inPassage «bar-hedya» = true ∧
     (words.drop 21).take 10 = ["הב", "לי", "זוזא", "ולא", "יהב", "ליה", "לא", "א\"ל", "ולא", "מידי"] ∧
     (words.drop 38).take 8 = ["הב", "לי", "זוזא", "ולא", "יהב", "ליה", "ולא", "א\"ל"]) ∧
    (reports557.take 2 = [(1,false),(2,false)]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «bar-hedya» = true ∧
     (words.drop 53).take 4 = ["נפל", "תכלא", "בכולהו", "שיראי"] ∧
     (words.drop 75).take 3 = ["אייתוהו", "לבר", "הדיא"]) ∧
    (reports557.filter (fun r => r.2) = [(3,true)]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWardrobeKeepersDreams
