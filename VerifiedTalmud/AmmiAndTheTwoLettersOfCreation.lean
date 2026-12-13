import VerifiedTalmud.Catalog
/-! 29b:7–10. List the two assignments of he and yod in present-world order first. Use the letter immediately following the initial bet in the quoted word as the constraint for this world. Exactly one pairing survives. The letters left after the first two reproduce the four-letter verb in the proposed reading. The two occurrences flanking the reading instruction are identical after vocalization is stripped. -/
namespace Talmud.AmmiAndTheTwoLettersOfCreation
open Catalog

def paragraph7 : List String := ["חטרי", "להו", "לגגיה", "דחי\"ת", "כלומר", "חי", "הוא", "ברומו", "של", "עולם", "ותלו", "ליה", "לכרעיה", "דה\"י", "כדבעא", "מיניה", "רבי", "יהודה", "נשיאה", "מר'", "אמי", "מאי", "דכתיב", "(ישעיהו", "כו,", "ד)", "בטחו", "ביי'", "עדי", "עד", "כי", "ביה", "יי'", "צור", "עולמים", "אמר", "ליה", "כל", "התולה", "בטחונו", "בהקב\"ה", "הרי", "לו", "מחסה", "בעולם", "הזה", "ולעולם", "הבא"]
def paragraph8 : List String := ["אמר", "ליה", "אנא", "הכי", "קא", "קשיא", "לי", "מאי", "שנא", "דכתיב", "ביה", "ולא", "כתיב", "יה"]
def paragraph9 : List String := ["כדדרש", "ר'", "יהודה", "בר", "ר'", "אילעאי", "אלו", "שני", "עולמות", "שברא", "הקב\"ה", "אחד", "בה\"י", "ואחד", "ביו\"ד", "ואיני", "יודע", "אם", "העולם", "הבא", "ביו\"ד", "והעולם", "הזה", "בה\"י", "אם", "העולם", "הזה", "ביו\"ד", "והעולם", "הבא", "בה\"י"]
def paragraph10 : List String := ["כשהוא", "אומר", "(בראשית", "ב,", "ד)", "אלה", "תולדות", "השמים", "והארץ", "בהבראם", "אל", "תקרי", "בהבראם", "אלא", "בה\"י", "בראם", "[הוי", "אומר", "העולם", "הזה", "בה\"י", "והעולם", "הבא", "ביו\"ד]"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def alternatives : List (String × String) := [("ה","י"),("י","ה")]
def reading := ((words.drop 102).take 4).map letters
def glyph := (reading.headD []).drop 1 |>.take 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 20).take 1 = ["אמי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 67).take 1 = ["אילעאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 55).take 7 = ["מאי", "שנא", "דכתיב", "ביה", "ולא", "כתיב", "יה"] ∧
     (words.drop 73).take 4 = ["אחד", "בה\"י", "ואחד", "ביו\"ד"] ∧
     (words.drop 103).take 3 = ["אל", "תקרי", "בהבראם"]) ∧
    (alternatives.filter (fun p => p.1.toList == glyph) = [("ה","י")]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 105).take 4 = ["בהבראם", "אלא", "בה\"י", "בראם"] ∧
     (words.drop 111).take 3 = ["העולם", "הזה", "בה\"י"] ∧
     (words.drop 114).take 3 = ["והעולם", "הבא", "ביו\"ד]"]) ∧
    (reading.head? = reading.getLast? ∧ glyph = "ה".toList ∧ (reading.headD []).drop 2 = "בראם".toList) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmmiAndTheTwoLettersOfCreation
