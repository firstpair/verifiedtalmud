import VerifiedTalmud.Catalog
/-! 40a:5–7. Let l and m be the two measures. The first view requires most of the head, modeled on a head of one hundred hairs. Rabbi Shimon ben Yehuda reports the second view in the name of a sage given by abbreviation. -/
namespace Talmud.HairsThatVoidANaziriteCount
open Catalog

def paragraph5 : List String := ["אמר", "רב", "חסדא", "ללקות", "באחת", "לעכב", "בשתים", "לסתור", "אינו", "סותר", "אלא", "ברוב", "ראשו", "ובתער"]
def paragraph6 : List String := ["בתער", "אין", "במידי", "אחרינא", "לא", "והקתני", "מנין", "לרבות", "את", "כל", "המעבירין", "אלא", "אימא", "כעין", "תער"]
def paragraph7 : List String := ["תניא", "נמי", "הכי", "נזיר", "שתלש", "מירט", "סיפסף", "כל", "שהוא", "אינו", "סותר", "אלא", "ברוב", "ראשו", "ובתער", "רבי", "שמעון", "בן", "יהודה", "אומר", "משום", "ר\"ש", "כשם", "ששתי", "שערות", "מעכבות", "בו", "כך", "שתי", "שערות", "סותרות", "בו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev nullifyAt (firstView : Bool) (hairs total : Nat) : Bool := if firstView then decide (total < 2 * hairs) else decide (2 ≤ hairs)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 45).take 3 = ["שמעון", "בן", "יהודה"]) else
  false

theorem textualCase (l m : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-shimon-b-yehudah» = true ∧
     (words.drop 3).take 4 = ["ללקות", "באחת", "לעכב", "בשתים"]) ∧
    (l = 1 → m = 2 → l < m ∧ l + m = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-shimon-b-yehudah» = true ∧
     (words.drop 51).take 10 = ["כשם", "ששתי", "שערות", "מעכבות", "בו", "כך", "שתי", "שערות", "סותרות", "בו"]) ∧
    (nullifyAt false 2 100 = true ∧ nullifyAt true 2 100 = false ∧ nullifyAt true 51 100 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HairsThatVoidANaziriteCount
