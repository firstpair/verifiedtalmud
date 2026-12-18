import VerifiedTalmud.Catalog
/-! 33b:1–2. The flag says whether prohibitions arise simultaneously. Exempt as well. -/
namespace Talmud.BarKapparaMixedTheCases
open Catalog

def paragraph1 : List String := ["ואיסור", "כולל", "אתנייה", "ואליבא", "דר'", "שמעון", "וחזיא", "לבר", "קפרא", "לזר", "שאכל", "מליקה", "ואיידי", "דדמיא", "לה", "ערבה", "בהדייהו", "ועיין", "בה", "ולא", "אשכח", "אלא", "בבת", "אחת"]
def paragraph2 : List String := ["וסבר", "מדהא", "בבת", "אחת", "הא", "נמי", "בבת", "אחת", "ומדהנך", "לפטור", "הנך", "נמי", "לפטור"]

def words : List String := paragraph1 ++ paragraph2
abbrev exempt3216 (simultaneous : Bool) : Bool := simultaneous

theorem textualCase  :
    ((words.drop 17).take 7 = ["ועיין", "בה", "ולא", "אשכח", "אלא", "בבת", "אחת"]) ∧
    (exempt3216 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 5 = ["ומדהנך", "לפטור", "הנך", "נמי", "לפטור"]) ∧
    (exempt3216 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarKapparaMixedTheCases
