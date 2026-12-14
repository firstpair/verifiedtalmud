import VerifiedTalmud.Catalog
/-! 56a:9–10. By hand and not with a nail. It speaks of a water bird, whose membrane is soft; there a broken skull bone suffices even with the membrane unpierced. -/
namespace Talmud.InspectingByHandNotNail
open Catalog

def paragraph9 : List String := ["תסתיים", "דרבי", "יהודה", "הוא", "דבדיק", "בידא", "דתניא", "רבי", "שמעון", "בן", "אלעזר", "אומר", "משום", "רבי", "יהודה", "בודקין", "לחולדה", "ביד", "אבל", "לא", "במסמר", "נשבר", "העצם", "אע\"פ", "שלא", "ניקב", "קרום", "של", "מוח", "תסתיים"]
def paragraph10 : List String := ["הא", "גופא", "קשיא", "אמרת", "בודקין", "לחולדה", "ביד", "אבל", "לא", "במסמר", "אלמא", "אית", "ליה", "בדיקותא", "והדר", "תני", "נשבר", "העצם", "אף", "על", "פי", "שלא", "ניקב", "קרום", "של", "מוח", "אלמא", "לית", "ליה", "בדיקותא", "סיפא", "אתאן", "לעוף", "של", "מים", "הואיל", "ואין", "לו", "קרום", "אין", "לו", "קרום", "סלקא", "דעתך", "אלא", "הואיל", "וקרומו", "רך"]

def words : List String := paragraph9 ++ paragraph10
abbrev validInspection (byHand byNail : Bool) := byHand && !byNail
abbrev tereifa (boneBroken membranePierced softMembrane : Bool) := membranePierced || (boneBroken && softMembrane)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 8).take 3 = ["שמעון", "בן", "אלעזר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 3 = ["משום", "רבי", "יהודה"]) else
  false

theorem textualCase (h n : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 6 = ["בודקין", "לחולדה", "ביד", "אבל", "לא", "במסמר"]) ∧
    (validInspection h n = true ↔ h = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases n <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 60).take 5 = ["סיפא", "אתאן", "לעוף", "של", "מים"]) ∧
    (tereifa true false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.InspectingByHandNotNail
