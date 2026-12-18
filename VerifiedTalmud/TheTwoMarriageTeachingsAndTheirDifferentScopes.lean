import VerifiedTalmud.Catalog
/-! 49a:21–22. Record the two stated reasons for a father’s absence in the argument about education. No prediction about actual families is assumed. Compare only the stated choices of marriage partners. The first recommendation concerns the man’s marriage and the second also his daughter’s. -/
namespace Talmud.TheTwoMarriageTeachingsAndTheirDifferentScopes
open Catalog

def paragraph21 : List String := ["ת\"ר", "לעולם", "ימכור", "אדם", "כל", "מה", "שיש", "לו", "וישא", "בת", "ת\"ח", "שאם", "מת", "או", "גולה", "מובטח", "לו", "שבניו", "ת\"ח", "ואל", "ישא", "בת", "ע\"ה", "שאם", "מת", "או", "גולה", "בניו", "ע\"ה"]
def paragraph22 : List String := ["ת\"ר", "לעולם", "ימכור", "אדם", "כל", "מה", "שיש", "לו", "וישא", "בת", "ת\"ח", "וישיא", "בתו", "לת\"ח", "משל", "לענבי", "הגפן", "בענבי", "הגפן", "דבר", "נאה", "ומתקבל", "ולא", "ישא", "בת", "עם", "הארץ", "משל", "לענבי", "הגפן", "בענבי", "הסנה", "דבר", "כעור"]

def words : List String := paragraph21 ++ paragraph22
abbrev concern1532 (death exile : Bool) := death || exile
abbrev matches1532 (wifeFamily daughterMatch : Bool) := wifeFamily && daughterMatch

theorem textualCase (d e : Bool) :
    ((words.drop 11).take 8 = ["שאם", "מת", "או", "גולה", "מובטח", "לו", "שבניו", "ת\"ח"]) ∧
    (concern1532 d e ≠ d ↔ d = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases e <;> decide

theorem consequence (w m : Bool) :
    ((words.drop 8).take 3 = ["וישא", "בת", "ת\"ח"] ∧
     (words.drop 37).take 6 = ["וישא", "בת", "ת\"ח", "וישיא", "בתו", "לת\"ח"]) ∧
    (matches1532 w m ≠ w ↔ w = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases m <;> decide

end Talmud.TheTwoMarriageTeachingsAndTheirDifferentScopes
