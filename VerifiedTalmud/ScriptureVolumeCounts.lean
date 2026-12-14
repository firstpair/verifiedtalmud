import VerifiedTalmud.Catalog
/-! 13b:9. Count one bound volume for Rabbi Meir and one for each of the three divisions for Rabbi Yehuda. Assume only that there are at least three books, one in each division. The number of books is not stated here. -/
namespace Talmud.ScriptureVolumeCounts
open Catalog

def words : List String := ["תנו", "רבנן", "מדביק", "אדם", "תורה", "נביאים", "וכתובים", "כאחד", "דברי", "רבי", "מאיר", "ר'", "יהודה", "אומר", "תורה", "בפני", "עצמה", "נביאים", "בפני", "עצמן", "וכתובים", "בפני", "עצמן", "וחכמים", "אומרים", "כל", "אחד", "ואחד", "בפני", "עצמו"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 10).take 1 = ["מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 1 = ["יהודה"]) else
  false

theorem textualCase (m y : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 4 = ["תורה", "נביאים", "וכתובים", "כאחד"]) ∧
    (m = 1 → y = 3 → y - m = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (y b : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 9 = ["תורה", "בפני", "עצמה", "נביאים", "בפני", "עצמן", "וכתובים", "בפני", "עצמן"] ∧
     (words.drop 25).take 5 = ["כל", "אחד", "ואחד", "בפני", "עצמו"]) ∧
    (y = 3 → 3 ≤ b → y ≤ b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ScriptureVolumeCounts
