import VerifiedTalmud.Catalog
/-! 32a:2–5. One after each of the last three blessings named; none after the blessing that includes kingship. The Gemara restates the objection as asking why ten verses are needed rather than nine. -/
namespace Talmud.KingshipWithoutABlast
open Catalog

def paragraph2 : List String := ["מתני׳", "סדר", "ברכות", "אומר", "אבות", "וגבורות", "וקדושת", "השם", "וכולל", "מלכיות", "עמהן", "ואינו", "תוקע"]
def paragraph3 : List String := ["קדושת", "היום", "ותוקע", "זכרונות", "ותוקע", "שופרות", "ותוקע", "ואומר", "עבודה", "והודאה", "וברכת", "כהנים", "דברי", "ר'", "יוחנן", "בן", "נורי"]
def paragraph4 : List String := ["אמר", "לו", "ר\"ע", "אם", "אינו", "תוקע", "למלכיות", "למה", "הוא", "מזכיר", "אלא", "אומר", "אבות", "וגבורות", "וקדושת", "השם", "וכולל", "מלכיות", "עם", "קדושת", "היום", "ותוקע", "זכרונות", "ותוקע", "שופרות", "ותוקע", "ואומר", "עבודה", "והודאה", "וברכת", "כהנים:"]
def paragraph5 : List String := ["גמ׳", "אמר", "לו", "ר\"ע", "אם", "אינו", "תוקע", "למלכיות", "למה", "הוא", "מזכיר", "למה", "הוא", "מזכיר", "רחמנא", "אמר", "אידכר", "אלא", "למה", "עשר", "לימא", "תשע", "דהואיל", "ואשתני", "אשתני"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 27).take 3 = ["יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 13).take 7 = ["קדושת", "היום", "ותוקע", "זכרונות", "ותוקע", "שופרות", "ותוקע"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (ten nine : Nat) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 78).take 5 = ["אלא", "למה", "עשר", "לימא", "תשע"]) ∧
    (ten = 10 → nine = 9 → nine < ten ∧ ten - nine = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.KingshipWithoutABlast
