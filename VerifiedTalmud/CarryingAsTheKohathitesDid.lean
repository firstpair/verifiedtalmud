import VerifiedTalmud.Catalog
/-! 92a:5–6. The first flag marks carrying in the usual way, the second carrying above ten handbreadths, the third that the Kohathites’ way of carrying counts as the model. He did not carry out as people usually do. Yes: the Kohathites carried the altar, ten cubits high like the Tabernacle, on their shoulders, so above ten handbreadths. The Amora is written ר"א; the English reads Rabbi Elazar, but the abbreviation is not resolved here. -/
namespace Talmud.CarryingAsTheKohathitesDid
open Catalog

def paragraph5 : List String := ["מתני׳", "המוציא", "בין", "בימינו", "בין", "בשמאלו", "בתוך", "חיקו", "או", "על", "כתיפיו", "חייב", "שכן", "משא", "בני", "קהת", "כלאחר", "ידו", "ברגלו", "בפיו", "ובמרפקו", "באזנו", "ובשערו", "ובפונדתו", "ופיה", "למטה", "בין", "פונדתו", "לחלוקו", "ובשפת", "חלוקו", "במנעלו", "בסנדלו", "פטור", "שלא", "הוציא", "כדרך", "המוציאין:"]
def paragraph6 : List String := ["גמ׳", "אמר", "ר\"א", "המוציא", "משאוי", "למעלה", "מעשרה", "טפחים", "חייב", "שכן", "משא", "בני", "קהת", "ומשא", "בני", "קהת", "מנלן", "דכתיב", "(במדבר", "ג,", "כו)", "על", "המשכן", "ועל", "המזבח", "סביב", "מקיש", "מזבח", "למשכן", "מה", "משכן", "י'", "אמות", "אף", "מזבח", "י'", "אמות"]

def words : List String := paragraph5 ++ paragraph6
abbrev liable (usualWay aboveTen kohathRule : Bool) := usualWay && (!aboveTen || kohathRule)

theorem textualCase (a k : Bool) :
    ((words.drop 33).take 4 = ["פטור", "שלא", "הוציא", "כדרך"]) ∧
    (liable false a k = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases k <;> decide

theorem consequence (k : Bool) :
    ((words.drop 41).take 6 = ["המוציא", "משאוי", "למעלה", "מעשרה", "טפחים", "חייב"]) ∧
    (liable true true true = true ∧ liable true false k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.CarryingAsTheKohathitesDid
