import VerifiedTalmud.Catalog
/-! 14a:5. Count the two occurrences in Yehuda’s account without inferring a general minimum. Read the answer at the end of the report and isolate its two middle words. -/
namespace Talmud.TarfonCallsForTheResponse
open Catalog

def words : List String := ["ואכתי", "מיבעי", "ליה", "לכדתניא", "אמר", "רבי", "יהודה", "פעם", "אחת", "היינו", "יושבים", "לפני", "ר'", "טרפון", "ובאתה", "יבמה", "לחלוץ", "ואמר", "לנו", "ענו", "כולכם", "ואמרו", "חלוץ", "הנעל", "חלוץ", "הנעל", "ההוא", "מונקרא", "שמו", "נפקא:"]

abbrev response := ["חלוץ","הנעל"]
abbrev recital := (words.drop 22).take 4
abbrev sourceClause := words.reverse.take 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 12).take 2 = ["ר'", "טרפון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 4).take 10 = ["אמר", "רבי", "יהודה", "פעם", "אחת", "היינו", "יושבים", "לפני", "ר'", "טרפון"] ∧
     (words.drop 19).take 7 = ["ענו", "כולכם", "ואמרו", "חלוץ", "הנעל", "חלוץ", "הנעל"]) ∧
    (recital = response ++ response) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 26).take 4 = ["ההוא", "מונקרא", "שמו", "נפקא:"]) ∧
    ((sourceClause.reverse.drop 1).take 2 = ["מונקרא","שמו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TarfonCallsForTheResponse
