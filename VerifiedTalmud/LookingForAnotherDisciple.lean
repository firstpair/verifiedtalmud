import VerifiedTalmud.Catalog
/-! 23a:10. Rabbi Elai continues his report from Rabbi Eliezer in paragraphs 8 and 9. Arkablin as bitter herbs is the third teaching. Count Elai and the other corroborating students found by his search. Failure to find another reporter does not refute a teaching. -/
namespace Talmud.LookingForAnotherDisciple
open Catalog

def words : List String := ["וכן", "שמעתי", "ממנו", "שיוצאין", "בערקבלין", "בפסח", "וחזרתי", "על", "כל", "תלמידיו", "ובקשתי", "לי", "חבר", "ולא", "מצאתי:"]

abbrev reports582 := ["enclosure","courtyard","arkablin"]
abbrev witnesses582 (others : Nat) := others + 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilai-(i)» then decide ((words.drop 1).take 1 = ["שמעתי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 1 = ["ממנו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ilai-(i)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 6 = ["וכן", "שמעתי", "ממנו", "שיוצאין", "בערקבלין", "בפסח"]) ∧
    (reports582.length = 3 ∧ reports582[2]? = some "arkablin") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 9 = ["וחזרתי", "על", "כל", "תלמידיו", "ובקשתי", "לי", "חבר", "ולא", "מצאתי:"]) ∧
    (witnesses582 n = 1 ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold witnesses582
  omega

end Talmud.LookingForAnotherDisciple
