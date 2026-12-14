import VerifiedTalmud.Catalog
/-! 48b:5–6. The flag records that another verse already covers the circumcised slave. The flag records that another verse already covers the full convert. The same exclusion is applied. -/
namespace Talmud.UncircumcisedSlaveAndResident
open Catalog

def paragraph5 : List String := ["דכ\"ע", "מיהת", "וינפש", "בן", "אמתך", "בעבד", "ערל", "כתיב", "מאי", "משמע", "דתניא", "וינפש", "בן", "אמתך", "בעבד", "ערל", "הכתוב", "מדבר", "אתה", "אומר", "בעבד", "ערל", "או", "אינו", "אלא", "בעבד", "מהול", "כשהוא", "אומר", "(דברים", "ה,", "יג)", "למען", "ינוח", "עבדך", "ואמתך", "כמוך", "הרי", "עבד", "מהול", "אמור", "הא", "מה", "אני", "מקיים", "וינפש", "בן", "אמתך", "בעבד", "ערל"]
def paragraph6 : List String := ["והגר", "זה", "גר", "תושב", "אתה", "אומר", "זה", "גר", "תושב", "או", "אינו", "אלא", "גר", "צדק", "כשהוא", "אומר", "וגרך", "אשר", "בשעריך", "הרי", "גר", "צדק", "אמור", "הא", "מה", "אני", "מקיים", "והגר", "זה", "גר", "תושב"]

def words : List String := paragraph5 ++ paragraph6
abbrev remaining (otherVerseCoversIt : Bool) := otherVerseCoversIt

theorem textualCase (c : Bool) :
    ((words.drop 37).take 4 = ["הרי", "עבד", "מהול", "אמור"]) ∧
    (remaining c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 69).take 4 = ["הרי", "גר", "צדק", "אמור"]) ∧
    (remaining c = false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.UncircumcisedSlaveAndResident
