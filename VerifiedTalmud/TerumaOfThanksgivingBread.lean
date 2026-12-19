import VerifiedTalmud.Catalog
/-! 12b:1–4. Chamber teruma. Separated in kneading. -/
namespace Talmud.TerumaOfThanksgivingBread
open Catalog

def paragraph1 : List String := ["והא", "תרומת", "לחמי", "תודה", "לאחר", "זריקת", "דמים", "היא"]
def paragraph2 : List String := ["אימא", "כתרומת", "הלשכה", "אסור"]
def paragraph3 : List String := ["אבל", "תרומת", "לחמי", "תודה", "מאי", "מותר", "ליתני", "לחמי", "תודה", "וכל", "שכן", "תרומתו", "הא", "קא", "משמע", "לן", "תרומת", "לחמי", "תודה", "תרומתו", "היא"]
def paragraph4 : List String := ["ואי", "בעית", "אימא", "תרומת", "לחמי", "תודה", "נמי", "קודם", "זריקת", "דמים", "הוא", "כגון", "דאפרשינהו", "בלישה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev forbidden5285 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 4 = ["אימא", "כתרומת", "הלשכה", "אסור"]) ∧
    (forbidden5285 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 44).take 3 = ["כגון", "דאפרשינהו", "בלישה"]) ∧
    (forbidden5285 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TerumaOfThanksgivingBread
