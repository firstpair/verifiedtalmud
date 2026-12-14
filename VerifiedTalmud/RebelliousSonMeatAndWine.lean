import VerifiedTalmud.Catalog
/-! 70a:3–4. The flag marks such a meal. The flags mark meat and wine. -/
namespace Talmud.RebelliousSonMeatAndWine
open Catalog

def paragraph3 : List String := ["אכל", "בחבורת", "מצוה", "אכל", "בעיבור", "החדש", "אכל", "מעשר", "שני", "בירושלים", "אכל", "נבילות", "וטריפות", "שקצים", "ורמשים", "(אכל", "טבל", "ומעשר", "ראשון", "שלא", "נטלה", "תרומתו", "ומעשר", "שני", "והקדש", "שלא", "נפדו)"]
def paragraph4 : List String := ["אכל", "דבר", "שהוא", "מצוה", "ודבר", "שהוא", "עבירה", "אכל", "כל", "מאכל", "ולא", "אכל", "בשר", "שתה", "כל", "משקה", "ולא", "שתה", "יין", "אינו", "נעשה", "בן", "סורר", "ומורה", "עד", "שיאכל", "בשר", "וישתה", "יין", "שנאמר", "(דברים", "כא,", "כ)", "זולל", "וסובא", "ואע\"פ", "שאין", "ראיה", "לדבר", "זכר", "לדבר", "שנאמר", "(משלי", "כג,", "כ)", "אל", "תהי", "בסובאי", "יין", "בזוללי", "בשר", "למו:"]

def words : List String := paragraph3 ++ paragraph4
abbrev counts (mitzvaMeal : Bool) := !mitzvaMeal
abbrev rebellious (meat wine : Bool) := meat && wine

theorem textualCase (m : Bool) :
    ((words.drop 0).take 3 = ["אכל", "בחבורת", "מצוה"]) ∧
    (counts m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m w : Bool) :
    ((words.drop 51).take 5 = ["עד", "שיאכל", "בשר", "וישתה", "יין"]) ∧
    (rebellious m w = true ↔ m = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

end Talmud.RebelliousSonMeatAndWine
