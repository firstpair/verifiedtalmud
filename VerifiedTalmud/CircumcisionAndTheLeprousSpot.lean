import VerifiedTalmud.Catalog
/-! 132b:7–8. By an a fortiori inference: circumcision overrides the stringent Shabbat, so it should override leprosy. The first flag marks that circumcision overrides Shabbat, the second that leprosy is the lighter of the two. Perhaps leprosy is the more stringent, since it overrides the Temple service, which itself overrides Shabbat; then the inference fails whatever circumcision does to Shabbat. -/
namespace Talmud.CircumcisionAndTheLeprousSpot
open Catalog

def paragraph7 : List String := ["הכי", "קאמר", "ימול", "בשר", "ערלתו", "ואע\"פ", "שיש", "בהרת", "ומה", "אני", "מקיים", "השמר", "בנגע", "הצרעת", "בשאר", "מקומות", "חוץ", "ממילה", "אבל", "מילה", "דוחה", "את", "הצרעת", "מ\"ט", "דאתיא", "מק\"ו", "ומה", "שבת", "חמורה", "מילה", "דוחה", "אותה", "צרעת", "לא", "כ\"ש"]
def paragraph8 : List String := ["ומאי", "או", "אינו", "דקאמר", "הדר", "קאמר", "ממאי", "דשבת", "חמירא", "דילמא", "צרעת", "חמירא", "שכן", "דוחה", "את", "העבודה", "ועבודה", "דוחה", "את", "השבת", "ת\"ל", "בשר", "ואע\"פ", "שיש", "שם", "בהרת"]

def words : List String := paragraph7 ++ paragraph8
abbrev overridesLeprosy (overridesShabbat leprosyLighter : Bool) : Bool := overridesShabbat && leprosyLighter

theorem textualCase  :
    ((words.drop 26).take 6 = ["ומה", "שבת", "חמורה", "מילה", "דוחה", "אותה"]) ∧
    (overridesLeprosy true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 47).take 8 = ["שכן", "דוחה", "את", "העבודה", "ועבודה", "דוחה", "את", "השבת"]) ∧
    (overridesLeprosy s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CircumcisionAndTheLeprousSpot
