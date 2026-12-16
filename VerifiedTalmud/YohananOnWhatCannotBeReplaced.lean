import VerifiedTalmud.Catalog
/-! 23a:13. In order the promised replacements are gold, silver, copper and iron. Each material occurs once on the replacement side. The next clause puts a question where a substitute would be named. The closing citation of Joel supplies no fifth material. -/
namespace Talmud.YohananOnWhatCannotBeReplaced
open Catalog

def words : List String := ["וא\"ר", "יוחנן", "אוי", "להם", "לעובדי", "כוכבים", "שאין", "להם", "תקנה", "שנא'", "(ישעיהו", "ס,", "יז)", "תחת", "הנחשת", "אביא", "זהב", "ותחת", "הברזל", "אביא", "כסף", "ותחת", "העצי'", "נחשת", "ותחת", "האבנים", "ברזל", "תחת", "ר\"ע", "וחביריו", "מאי", "מביאין", "ועליהם", "הוא", "אומר", "(יואל", "ד,", "כא)", "ונקיתי", "דמם", "לא", "נקיתי:"]

abbrev replacements121 := [words[16]!,words[20]!,words[23]!,words[26]!]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «isaiah» then decide ((words.drop 10).take 1 = ["(ישעיהו"]) else
  if p = «rabbi-akiva» then decide ((words.drop 28).take 1 = ["ר\"ע"]) else
  if p = «yoel» then decide ((words.drop 35).take 1 = ["(יואל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «isaiah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «yoel» = true ∧
     (words.drop 0).take 2 = ["וא\"ר", "יוחנן"] ∧
     (words.drop 13).take 14 = ["תחת", "הנחשת", "אביא", "זהב", "ותחת", "הברזל", "אביא", "כסף", "ותחת", "העצי'", "נחשת", "ותחת", "האבנים", "ברזל"]) ∧
    (replacements121 = ["זהב","כסף","נחשת","ברזל"] ∧ replacements121.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «isaiah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «yoel» = true ∧
     (words.drop 27).take 5 = ["תחת", "ר\"ע", "וחביריו", "מאי", "מביאין"] ∧
     (words.drop 35).take 7 = ["(יואל", "ד,", "כא)", "ונקיתי", "דמם", "לא", "נקיתי:"]) ∧
    (words[30]? = some "מאי" ∧ words[31]? = some "מביאין" ∧ words.getLast? = some "נקיתי:") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananOnWhatCannotBeReplaced
