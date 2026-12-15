import VerifiedTalmud.Catalog
/-! 12a:5–6. The first flag marks a decision before Rosh HaShana, the second that Adar is the month added. Not before Rosh HaShana, and even then only Adar. The first flag marks an intercalation decided early, the second the rule that it may be done only after Rosh HaShana. The Sages of the Land of Israel had sought to fix one early. -/
namespace Talmud.IntercalationAndTheMessageToRava
open Catalog

def paragraph5 : List String := ["ת\"ר", "אין", "מעברין", "את", "השנה", "לפני", "ראש", "השנה", "ואם", "עיברוה", "אינה", "מעוברת", "אבל", "מפני", "הדחק", "מעברין", "אותה", "אחר", "ראש", "השנה", "מיד", "ואעפ\"כ", "אין", "מעברין", "אלא", "אדר"]
def paragraph6 : List String := ["איני", "והא", "שלחו", "ליה", "לרבא", "זוג", "בא", "מרקת", "ותפשו", "נשר", "ובידם", "דברים", "הנעשה", "בלוז", "ומאי", "ניהו", "תכלת", "בזכות", "הרחמים", "ובזכותם", "יצאו", "בשלום"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayIntercalate (beforeRH adar : Bool) : Bool := !beforeRH && adar
abbrev objection (decidedEarly onlyAfter : Bool) : Bool := decidedEarly && onlyAfter

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 30).take 1 = ["לרבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 7 = ["אין", "מעברין", "את", "השנה", "לפני", "ראש", "השנה"]) ∧
    (mayIntercalate true a = false ∧ mayIntercalate false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 31).take 5 = ["זוג", "בא", "מרקת", "ותפשו", "נשר"]) ∧
    (objection true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.IntercalationAndTheMessageToRava
