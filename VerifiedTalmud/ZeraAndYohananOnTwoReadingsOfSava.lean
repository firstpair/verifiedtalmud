import VerifiedTalmud.Catalog
/-! 14a:18–19. The same five consonantal words support two readings. One concerns a week without a dream and the other being sated with Torah. The versions differ as printed. Remove the initial conjunction from the first word of the quotation. Its remaining consonants match both sides of the instruction to read differently. -/
namespace Talmud.ZeraAndYohananOnTwoReadingsOfSava
open Catalog

def paragraph18 : List String := ["(ו)א\"ר", "יונה", "א\"ר", "זירא", "כל", "הלן", "שבעת", "ימים", "בלא", "חלום", "נקרא", "רע", "שנאמר", "(משלי", "יט,", "כג)", "ושבע", "ילין", "בל", "יפקד", "רע", "אל", "תקרי", "שבע", "אלא", "שבע"]
def paragraph19 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבי", "חייא", "בר", "אבא", "הכי", "א\"ר", "חייא", "א\"ר", "יוחנן", "כל", "המשביע", "עצמו", "מדברי", "תורה", "ולן", "אין", "מבשרין", "אותו", "בשורות", "רעות", "שנאמר", "ושבע", "ילין", "בל", "יפקד", "רע:"]

def words : List String := paragraph18 ++ paragraph19
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def verseA := (words.drop 16).take 5
def verseB := (words.drop 51).take 5
def directive := (words.drop 23).take 3

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 1 = ["זירא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 4 = ["שבעת", "ימים", "בלא", "חלום"] ∧
     (words.drop 40).take 4 = ["המשביע", "עצמו", "מדברי", "תורה"] ∧
     (words.drop 51).take 5 = ["ושבע", "ילין", "בל", "יפקד", "רע:"]) ∧
    (verseA ≠ verseB ∧ verseA.map letters = verseB.map letters ∧ verseA.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 5 = ["אל", "תקרי", "שבע", "אלא", "שבע"] ∧
     (words.drop 16).take 5 = ["ושבע", "ילין", "בל", "יפקד", "רע"]) ∧
    (let stem := (letters (verseA.headD "")).drop 1; stem = "שבע".toList ∧ [directive.headD "",directive.getLast?.getD ""].map letters = [stem,stem]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZeraAndYohananOnTwoReadingsOfSava
