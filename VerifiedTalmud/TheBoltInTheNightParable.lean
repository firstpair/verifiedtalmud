import VerifiedTalmud.Catalog
/-! 10a:11. In this variant the aligned text attributes the parable to Rabban Gamliel. Displacing the bolt can make an initially locked door appear open. The parable varies intentional displacement in darkness. Its point concerns uncertainty about a report. -/
namespace Talmud.TheBoltInTheNightParable
open Catalog

def words : List String := ["איכא", "דאמרי", "הכי", "אמר", "ליה", "שמא", "במזיד", "הטיתה", "ועקרת", "לדשא", "ועברא", "אמשול", "לך", "משל", "למה", "הדבר", "דומה", "לאדם", "שהוא", "מהלך", "באישון", "לילה", "ואפילה", "היטה", "במזיד", "מצאו", "פתוח", "לא", "היטה", "במזיד", "מצאו", "נעול"]

abbrev appearsOpen635 (initiallyOpen displaced : Bool) := initiallyOpen || displaced

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 3).take 2 = ["אמר", "ליה"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 11 = ["איכא", "דאמרי", "הכי", "אמר", "ליה", "שמא", "במזיד", "הטיתה", "ועקרת", "לדשא", "ועברא"]) ∧
    (appearsOpen635 false true = appearsOpen635 true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 23).take 9 = ["היטה", "במזיד", "מצאו", "פתוח", "לא", "היטה", "במזיד", "מצאו", "נעול"]) ∧
    (appearsOpen635 false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheBoltInTheNightParable
