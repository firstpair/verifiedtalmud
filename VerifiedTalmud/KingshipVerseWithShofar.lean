import VerifiedTalmud.Catalog
/-! 32b:11. Two, Kingship and Shofarot. Only with Kingship, one section. -/
namespace Talmud.KingshipVerseWithShofar
open Catalog

def words : List String := ["מלכות", "שיש", "עמו", "תרועה", "כגון", "(במדבר", "כג,", "כא)", "ה'", "אלהיו", "עמו", "ותרועת", "מלך", "בו", "אומרה", "עם", "המלכיות", "ואומרה", "עם", "השופרות", "דברי", "ר'", "יוסי", "רבי", "יהודה", "אומר", "אינו", "אומרה", "אלא", "עם", "המלכיות", "בלבד"]

abbrev sections (p : Person) : Nat := if p = «rabbi-yose-b-chalafta» then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 21).take 2 = ["ר'", "יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 6 = ["ואומרה", "עם", "השופרות", "דברי", "ר'", "יוסי"]) ∧
    (sections «rabbi-yose-b-chalafta» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 5 = ["אינו", "אומרה", "אלא", "עם", "המלכיות"]) ∧
    (sections «rabbi-yehudah-b-ilai» = 1 ∧ sections «rabbi-yose-b-chalafta» ≠ sections «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KingshipVerseWithShofar
