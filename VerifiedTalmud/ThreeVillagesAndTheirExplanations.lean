import VerifiedTalmud.Catalog
/-! 57a:12. Compare the distinguishing second words following the common term for village. Limit the explicit attribution to the explanation introduced at the third heading. -/
namespace Talmud.ThreeVillagesAndTheirExplanations
open Catalog

def words : List String := ["אלו", "הן", "כפר", "ביש", "כפר", "שיחליים", "כפר", "דכריא", "כפר", "ביש", "דלא", "יהבי", "ביתא", "לאושפיזא", "כפר", "שיחליים", "שהיתה", "פרנסתן", "מן", "שחליים", "כפר", "דכריא", "אמר", "רבי", "יוחנן", "שהיו", "נשותיהן", "יולדות", "זכרים", "תחלה", "ויולדות", "נקבה", "באחרונה", "ופוסקות"]

abbrev villages := [words[3]?,words[5]?,words[7]?]
abbrev explained := [words[9]?,words[15]?,words[21]?]
abbrev lastHeading := (words.drop 20).take 5

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["אלו", "הן", "כפר", "ביש", "כפר", "שיחליים", "כפר", "דכריא"] ∧
     (words.drop 8).take 6 = ["כפר", "ביש", "דלא", "יהבי", "ביתא", "לאושפיזא"] ∧
     (words.drop 14).take 6 = ["כפר", "שיחליים", "שהיתה", "פרנסתן", "מן", "שחליים"]) ∧
    (villages.Nodup ∧ villages = explained) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 5 = ["כפר", "דכריא", "אמר", "רבי", "יוחנן"]) ∧
    (lastHeading = ["כפר","דכריא","אמר","רבי","יוחנן"] ∧ lastHeading[1]? = villages.getLast?.join) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeVillagesAndTheirExplanations
