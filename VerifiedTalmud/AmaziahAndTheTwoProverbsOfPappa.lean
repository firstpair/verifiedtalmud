import VerifiedTalmud.Catalog
/-! 103a:8–9. Search both paragraphs for the full six-word formula. It occurs twice, and the next word changes from one saying to the other. The formula for someone who does not know recurs three times between the two introductions. It is absent from the second saying. -/
namespace Talmud.AmaziahAndTheTwoProverbsOfPappa
open Catalog

def paragraph8 : List String := ["שחקתי", "עם", "אמציה", "ונתתי", "מלכי", "אדום", "בידו", "הביא", "אלהיהם", "והשתחוה", "להם", "שנאמר", "(דברי", "הימים", "ב", "כה,", "יד)", "ויהי", "אחרי", "(כן)", "בא", "אמציה", "מהכות", "את", "אדומים", "ויבא", "את", "אלהי", "בני", "שעיר", "ויעמידם", "[לו]", "לאלהים", "ולפניהם", "ישתחוה", "ולהם", "יקטר", "אמר", "רב", "פפא", "היינו", "דאמרי", "אינשי", "בכיי", "ליה", "למר", "דלא", "ידע", "חייכי", "למר", "דלא", "ידע", "ווי", "ליה", "למר", "דלא", "ידע", "בין", "טב", "לביש"]
def paragraph9 : List String := ["(ירמיהו", "לט,", "ג)", "ויבאו", "כל", "[שרי]", "מלך", "בבל", "(ויבאו)", "[וישבו]", "בשער", "התוך", "א\"ר", "יוחנן", "משום", "רשב\"י", "מקום", "שמחתכין", "בו", "הלכות", "אמר", "רב", "פפא", "היינו", "דאמרי", "אינשי", "באתרא", "דמריה", "תלא", "ליה", "זייניה", "תמן", "קולבא", "רעיא", "קולתיה", "תלא"]

def words : List String := paragraph8 ++ paragraph9
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def line := words.map letters
def frames := (List.range line.length).filter (fun i => (line.drop i).take 6 == ["אמר","רב","פפא","היינו","דאמרי","אינשי"].map letters)

def inPassage (p : Person) : Bool :=
  if p = «amaziah» then decide ((words.drop 2).take 1 = ["אמציה"]) else
  if p = «rav-pappa» then decide ((words.drop 38).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 73).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 75).take 1 = ["רשב\"י"]) else
  false

theorem textualCase  :
    (inPassage «amaziah» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 3 = ["שחקתי", "עם", "אמציה"] ∧
     (words.drop 37).take 6 = ["אמר", "רב", "פפא", "היינו", "דאמרי", "אינשי"] ∧
     (words.drop 76).take 4 = ["מקום", "שמחתכין", "בו", "הלכות"]) ∧
    (frames.length = 2 ∧ (frames.map (fun i => line[i+6]?)).eraseDups.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «amaziah» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 43).take 5 = ["בכיי", "ליה", "למר", "דלא", "ידע"] ∧
     (words.drop 48).take 4 = ["חייכי", "למר", "דלא", "ידע"] ∧
     (words.drop 52).take 8 = ["ווי", "ליה", "למר", "דלא", "ידע", "בין", "טב", "לביש"]) ∧
    (let starts := (List.range line.length).filter fun i => (line.drop i).take 3 == ["למר","דלא","ידע"].map letters; starts.length = 3 ∧ starts.all (fun i => frames.headD 0 < i && i < frames.getLast?.getD 0) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmaziahAndTheTwoProverbsOfPappa
