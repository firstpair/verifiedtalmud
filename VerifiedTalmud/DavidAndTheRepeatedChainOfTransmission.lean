import VerifiedTalmud.Catalog
/-! 107a:12. The second report adds a conjunction to the opening word. The initial five-word formula without that conjunction occurs just once. Ignoring the introductory verb, the four words from Rav Yehudah through Rav occur twice in the paragraph, followed by different words. The two reports share an attribution without sharing their claims. -/
namespace Talmud.DavidAndTheRepeatedChainOfTransmission
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "אפילו", "בשעת", "חליו", "של", "דוד", "קיים", "שמנה", "עשרה", "עונות", "שנאמר", "(תהלים", "ו,", "ז)", "יגעתי", "באנחתי", "אשחה", "בכל", "לילה", "מטתי", "בדמעתי", "ערשי", "אמסה", "ואמר", "רב", "יהודה", "אמר", "רב", "בקש", "דוד", "לעבוד", "ע\"ז", "שנאמר", "(שמואל", "ב", "טו,", "לב)", "ויהי", "דוד", "בא", "עד", "הראש", "אשר", "ישתחוה", "שם", "לאלהים", "ואין", "ראש", "אלא", "ע\"ז", "שנאמר", "(דניאל", "ב,", "לב)", "והוא", "צלמא", "רישיה", "די", "דהב", "טב"]

def chain := (List.range words.length).filter fun i => (words.drop i).take 5 == words.take 5

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 9).take 1 = ["דוד"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "אפילו"]) else
  false

theorem textualCase  :
    (inPassage «king-david» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 10 = ["אמר", "רב", "יהודה", "אמר", "רב", "אפילו", "בשעת", "חליו", "של", "דוד"] ∧
     (words.drop 27).take 7 = ["ואמר", "רב", "יהודה", "אמר", "רב", "בקש", "דוד"]) ∧
    (chain = [0]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 1).take 5 = ["רב", "יהודה", "אמר", "רב", "אפילו"] ∧
     (words.drop 28).take 5 = ["רב", "יהודה", "אמר", "רב", "בקש"]) ∧
    (((List.range words.length).filter fun i => (words.drop i).take 4 == (words.drop 1).take 4) = [1,28] ∧ words[5]? ≠ words[32]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DavidAndTheRepeatedChainOfTransmission
