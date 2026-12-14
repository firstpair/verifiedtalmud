import VerifiedTalmud.Catalog
/-! 32b:17. For the two speakers only, count the two Deuteronomy verses accepted by Rabbi Yose and rejected by Rabbi Yehuda. Let n count the retained verses. Both verses have the same attribution pattern. -/
namespace Talmud.TwoKingshipVerses
open Catalog

def words : List String := ["(דברים", "ד,", "לט)", "וידעת", "היום", "והשבות", "אל", "לבבך", "כי", "ה'", "הוא", "האלהים", "אין", "עוד", "מלכות", "דברי", "ר'", "יוסי", "ר'", "יהודה", "אומר", "אינה", "מלכות", "(דברים", "ד,", "לה)", "אתה", "הראת", "לדעת", "כי", "ה'", "הוא", "האלהים", "אין", "עוד", "מלבדו", "מלכות", "דברי", "ר'", "יוסי", "ר'", "יהודה", "אומר", "אינה", "מלכות:"]

abbrev countFor (speaker : Person) (available : Nat) := if speaker = «rabbi-yose-b-chalafta» then available else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 17).take 1 = ["יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 5 = ["וידעת", "היום", "והשבות", "אל", "לבבך"] ∧
     (words.drop 26).take 3 = ["אתה", "הראת", "לדעת"]) ∧
    (countFor «rabbi-yose-b-chalafta» 2 - countFor «rabbi-yehudah-b-ilai» 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 4 = ["מלכות", "דברי", "ר'", "יוסי"]) ∧
    (n ≤ 2 → (countFor «rabbi-yose-b-chalafta» n = countFor «rabbi-yehudah-b-ilai» n ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [countFor,h]

end Talmud.TwoKingshipVerses
