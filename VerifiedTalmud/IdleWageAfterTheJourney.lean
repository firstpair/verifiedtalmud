import VerifiedTalmud.Catalog
/-! 76b:3–4. Restrict the model to the baraita’s cases. A grievance carries zero monetary award. Represent the benefit of idleness by a deduction, floored at zero. No particular rate is assumed. -/
namespace Talmud.IdleWageAfterTheJourney
open Catalog

def paragraph3 : List String := ["איבעית", "אימא", "האי", "תנא", "חזרו", "נמי", "הטעו", "קרי", "ליה", "דתניא", "השוכר", "את", "האומנין", "והטעו", "את", "בעל", "הבית", "או", "בעל", "הבית", "הטעה", "אותן", "אין", "להם", "זה", "על", "זה", "אלא", "תרעומת"]
def paragraph4 : List String := ["במה", "דברים", "אמורים", "שלא", "הלכו", "אבל", "הלכו", "חמרים", "ולא", "מצאו", "תבואה", "פועלין", "ומצאו", "שדה", "כשהיא", "לחה", "נותן", "להן", "שכרן", "משלם", "אבל", "אינו", "דומה", "הבא", "טעון", "לבא", "ריקן", "עושה", "מלאכה", "ליושב", "ובטל"]

def words : List String := paragraph3 ++ paragraph4
abbrev award (went : Bool) (wage saving : Nat) := if went then wage - saving else 0

theorem textualCase (wage saving : Nat) :
    ((words.drop 22).take 7 = ["אין", "להם", "זה", "על", "זה", "אלא", "תרעומת"] ∧
     (words.drop 29).take 5 = ["במה", "דברים", "אמורים", "שלא", "הלכו"]) ∧
    (award false wage saving = 0) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (wage saving : Nat) :
    ((words.drop 45).take 4 = ["נותן", "להן", "שכרן", "משלם"] ∧
     (words.drop 49).take 11 = ["אבל", "אינו", "דומה", "הבא", "טעון", "לבא", "ריקן", "עושה", "מלאכה", "ליושב", "ובטל"]) ∧
    (award true wage saving < wage ↔ 0 < wage ∧ 0 < saving) := by
  refine ⟨by decide, ?_⟩
  unfold award; simp; omega

end Talmud.IdleWageAfterTheJourney
