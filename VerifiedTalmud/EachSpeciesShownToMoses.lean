import VerifiedTalmud.Catalog
/-! 42a:9. The first flag marks that God took one of each species, the second that He showed it to Moses; the word “this” teaches both. The first flag marks an animal shown as permitted, the second that it is a tereifa; the school of Rabbi Yishmael’s teaching is used here for the principle that a tereifa can live, and the shown animal may be eaten only if it is not a tereifa. -/
namespace Talmud.EachSpeciesShownToMoses
open Catalog

def words : List String := ["ואידך", "האי", "זאת", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדתנא", "דבי", "רבי", "ישמעאל", "דתנא", "דבי", "רבי", "ישמעאל", "זאת", "החיה", "אשר", "תאכלו", "מלמד", "שתפס", "הקב\"ה", "מכל", "מין", "ומין", "והראה", "לו", "למשה", "ואמר", "לו", "זאת", "אכול", "וזאת", "לא", "תיכול"]

abbrev shown (eachSpecies toMoses : Bool) := eachSpecies && toMoses
abbrev mayEat (shownPermitted isTereifa : Bool) := shownPermitted && !isTereifa

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 9).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  if p = «moses» then decide ((words.drop 27).take 2 = ["לו", "למשה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 23).take 6 = ["מכל", "מין", "ומין", "והראה", "לו", "למשה"]) ∧
    (shown true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 31).take 5 = ["זאת", "אכול", "וזאת", "לא", "תיכול"]) ∧
    (mayEat true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.EachSpeciesShownToMoses
