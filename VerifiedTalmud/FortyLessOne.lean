import VerifiedTalmud.Catalog
/-! 49b:7. Read the phrase as subtraction. Each explanation accounts for the same number of labors. The second is reported by Rabbi Yonatan in the name of Rabbi Shimon son of Rabbi Yose ben Lakonya. -/
namespace Talmud.FortyLessOne
open Catalog

def words : List String := ["אמר", "להו", "ר'", "חנינא", "בר", "חמא", "כנגד", "עבודות", "המשכן", "אמר", "להו", "ר'", "יונתן", "בר'", "אלעזר", "כך", "אמר", "רבי", "שמעון", "ברבי", "יוסי", "בן", "לקוניא", "כנגד", "מלאכה", "מלאכתו", "ומלאכת", "שבתורה", "ארבעים", "חסר", "אחת"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 3).take 3 = ["חנינא", "בר", "חמא"]) else
  if p = «rabbi-yonatan-b-elazar» then decide ((words.drop 12).take 1 = ["יונתן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     (words.drop 28).take 3 = ["ארבעים", "חסר", "אחת"]) ∧
    (n + 1 = 40 → n = 39) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     (words.drop 6).take 3 = ["כנגד", "עבודות", "המשכן"] ∧
     (words.drop 23).take 5 = ["כנגד", "מלאכה", "מלאכתו", "ומלאכת", "שבתורה"]) ∧
    (a + 1 = 40 → b + 1 = 40 → a = b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FortyLessOne
