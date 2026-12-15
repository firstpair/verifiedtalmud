import VerifiedTalmud.Catalog
/-! 14a:21. The first flag marks the place between “your God” and “true and firm”, the second following Rabbi Yehuda, whose view is the halakha. There one may not pause. The first flag marks a verse joining the two words, the second following Rabbi Yehuda. His reason is a verse that joins God and truth. -/
namespace Talmud.NoPauseBeforeTrueAndFirm
open Catalog

def words : List String := ["א\"ר", "אבהו", "א\"ר", "יוחנן", "הלכה", "כר'", "יהודה", "דאמר", "בין", "אלהיכם", "לאמת", "ויציב", "לא", "יפסיק", "א\"ר", "אבהו", "א\"ר", "יוחנן", "מאי", "טעמיה", "דרבי", "יהודה", "דכתיב"]

abbrev mayInterrupt (betweenGodAndTruth followsYehuda : Bool) : Bool := !(betweenGodAndTruth && followsYehuda)
abbrev joinedByVerse (verseJoins followsYehuda : Bool) : Bool := verseJoins && followsYehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 1 = ["יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 7 = ["דאמר", "בין", "אלהיכם", "לאמת", "ויציב", "לא", "יפסיק"]) ∧
    (mayInterrupt b true = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 5 = ["מאי", "טעמיה", "דרבי", "יהודה", "דכתיב"]) ∧
    (joinedByVerse true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.NoPauseBeforeTrueAndFirm
