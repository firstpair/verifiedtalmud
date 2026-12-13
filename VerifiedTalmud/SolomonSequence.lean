import VerifiedTalmud.Catalog
/-! 44a:6. First exposition only. Read the three nouns once in the teaching and again in the exposition of Proverbs. -/
namespace Talmud.SolomonSequence
open Catalog

def words : List String := ["תנו", "רבנן", "אשר", "בנה", "אשר", "נטע", "אשר", "ארש", "לימדה", "תורה", "דרך", "ארץ", "שיבנה", "אדם", "בית", "ויטע", "כרם", "ואח\"כ", "ישא", "אשה", "ואף", "שלמה", "אמר", "בחכמתו", "(משלי", "כד,", "כז)", "הכן", "בחוץ", "מלאכתך", "ועתדה", "בשדה", "לך", "אחר", "ובנית", "ביתך", "הכן", "בחוץ", "מלאכתך", "זה", "בית", "ועתדה", "בשדה", "לך", "זה", "כרם", "אחר", "ובנית", "ביתך", "זו", "אשה"]

def teaching := [words[14]?,words[16]?,words[19]?]
def gloss (p : Person) := if p = «king-solomon» then [words[40]?,words[45]?,words[50]?] else []
theorem agree : teaching = gloss «king-solomon» ∧ gloss «king-solomon» = [some "בית",some "כרם",some "אשה"] := by decide
theorem unique (a b c : Option String) :
    [a,b,c] = gloss «king-solomon» ↔ a = some "בית" ∧ b = some "כרם" ∧ c = some "אשה" := by
  rw [agree.2]; simp
theorem distinct : (gloss «king-solomon»).Nodup ∧ (gloss «king-solomon»).reverse ≠ teaching := by decide

end Talmud.SolomonSequence
