import VerifiedTalmud.Catalog
/-! 76b:1. The flags mark delay and a daughter who has reached adulthood. It is one who delays the marriage of his grown daughter. Rav Kahana is left unnamed, as the brief requires. ר"ע is Rabbi Akiva. The flags mark advice that serves the adviser and advice actually given: beware of it. -/
namespace Talmud.DelayingTheMarriageOfAGrownDaughter
open Catalog

def words : List String := ["הכי", "קאמר", "איזהו", "עני", "רשע", "ערום", "זה", "המשהא", "בתו", "בוגרת", "ואמר", "רב", "כהנא", "משום", "ר\"ע", "הוי", "זהיר", "מן", "היועצך", "לפי", "דרכו"]

abbrev cunningWicked (delays daughterGrown : Bool) : Bool := delays && daughterGrown
abbrev suspect (adviceServesHim offered : Bool) : Bool := adviceServesHim && offered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 14).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 4 = ["זה", "המשהא", "בתו", "בוגרת"]) ∧
    (cunningWicked true true = true ∧ cunningWicked d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 6 = ["הוי", "זהיר", "מן", "היועצך", "לפי", "דרכו"]) ∧
    (suspect true true = true ∧ suspect false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.DelayingTheMarriageOfAGrownDaughter
