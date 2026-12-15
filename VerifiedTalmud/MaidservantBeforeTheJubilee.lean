import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 65a:3–5. The flags mark that she showed two hairs and that the Jubilee is in force. An adult Hebrew maidservant goes free, so she would not still be with the master. The flags mark that she is an adult and that the Jubilee is in force. Hebrew servitude applies only when the Jubilee is observed, so today there is none. -/
namespace Talmud.MaidservantBeforeTheJubilee
open Catalog

def paragraph3 : List String := ["מתיב", "רב", "אויא", "מערימין", "על", "מעשר", "שני", "כיצד", "אומר", "אדם", "לבנו", "ובתו", "הגדולים", "לעבדו", "ושפחתו", "העברים", "הא", "לכם", "מעות", "הללו", "ופדו", "בהן", "מעשר", "שני", "זה", "(ואוכלו", "בלא", "חומש)"]
def paragraph4 : List String := ["האי", "שפחה", "ה\"ד", "אי", "דאתיא", "ב'", "שערות", "מאי", "בעיא", "גביה", "אלא", "לאו", "דלא", "אתיא", "ב'", "שערות", "הכא", "במאי", "עסקינן", "במעשר", "בזמן", "הזה", "דרבנן"]
def paragraph5 : List String := ["ואמה", "העבריה", "בזמן", "הזה", "מי", "איכא", "והתניא", "אין", "עבד", "עברי", "נוהג", "אלא", "בזמן", "שהיובל", "נוהג", "אלא", "בעציץ", "שאינו", "נקוב", "דרבנן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev stillMaidservant (adult jubileeInForce : Bool) : Bool := jubileeInForce && !adult

def inPassage (p : Person) : Bool :=
  if p = «rav-avya» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "אויא"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rav-avya» = true ∧
     (words.drop 31).take 7 = ["אי", "דאתיא", "ב'", "שערות", "מאי", "בעיא", "גביה"]) ∧
    (stillMaidservant true j = false ∧ stillMaidservant false true = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-avya» = true ∧
     (words.drop 58).take 8 = ["אין", "עבד", "עברי", "נוהג", "אלא", "בזמן", "שהיובל", "נוהג"]) ∧
    (stillMaidservant a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MaidservantBeforeTheJubilee
