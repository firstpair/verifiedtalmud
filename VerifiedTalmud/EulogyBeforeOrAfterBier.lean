import VerifiedTalmud.Catalog
/-! 153a:4. A true flag marks the Galilean custom of speaking before the bier. A false flag marks the Judean custom of speaking after it. The passage says the sayings do not conflict because each reflects its own place. The placement varies with the region alone. -/
namespace Talmud.EulogyBeforeOrAfterBier
open Catalog

def words : List String := ["בעא", "מניה", "רבי", "אלעזר", "מרב", "איזהו", "בן", "העוה\"ב", "א\"ל", "(ישעיהו", "ל,", "כא)", "ואזניך", "תשמענה", "דבר", "מאחריך", "לאמר", "זה", "הדרך", "לכו", "בו", "כי", "תאמינו", "וכי", "תשמאילו", "ר'", "חנינא", "אמר", "כל", "שדעת", "רבותינו", "נוחה", "הימנו", "(קהלת", "יב,", "ה)", "וסבבו", "בשוק", "הסופדים", "בני", "גלילא", "אמרי", "עשה", "דברים", "לפני", "מטתך", "בני", "יהודה", "אמרי", "עשה", "דברים", "לאחר", "מטתך", "ולא", "פליגי", "מר", "כי", "אתריה", "ומר", "כי", "אתריה"]

abbrev before (galilee : Bool) := galilee

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 1 = ["אלעזר"]) else
  if p = «rav» then decide ((words.drop 4).take 1 = ["מרב"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 26).take 1 = ["חנינא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 39).take 7 = ["בני", "גלילא", "אמרי", "עשה", "דברים", "לפני", "מטתך"]) ∧
    (before g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 46).take 7 = ["בני", "יהודה", "אמרי", "עשה", "דברים", "לאחר", "מטתך"]) ∧
    (before a ≠ before b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.EulogyBeforeOrAfterBier
