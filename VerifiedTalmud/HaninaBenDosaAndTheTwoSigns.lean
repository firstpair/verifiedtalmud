import VerifiedTalmud.Catalog
/-! 34b:12. In the Mishnah, an error is a bad sign for the speaker. The sign for those who sent him differs from the personal sign exactly for an error outside a representative role. In Rabbi Ḥanina ben Dosa’s account, one favorable sign and one unfavorable sign require opposite experiences of fluency. The signs model his reports, without predicting medical outcomes. -/
namespace Talmud.HaninaBenDosaAndTheTwoSigns
open Catalog

def words : List String := ["מתני׳", "המתפלל", "וטעה", "סימן", "רע", "לו", "ואם", "שליח", "צבור", "הוא", "סימן", "רע", "לשולחיו", "מפני", "ששלוחו", "של", "אדם", "כמותו", "אמרו", "עליו", "על", "ר'", "חנינא", "בן", "דוסא", "שהיה", "מתפלל", "על", "החולים", "ואומר", "זה", "חי", "וזה", "מת", "אמרו", "לו", "מנין", "אתה", "יודע", "אמר", "להם", "אם", "שגורה", "תפלתי", "בפי", "יודע", "אני", "שהוא", "מקובל", "ואם", "לאו", "יודע", "אני", "שהוא", "מטורף:"]

def adverse (error delegate : Bool) := error && delegate
def acceptedSign (fluent : Bool) := fluent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-dosa» then decide ((words.drop 22).take 3 = ["חנינא", "בן", "דוסא"]) else
  false

theorem textualCase (e d : Bool) :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 6).take 7 = ["ואם", "שליח", "צבור", "הוא", "סימן", "רע", "לשולחיו"] ∧
     (words.drop 14).take 4 = ["ששלוחו", "של", "אדם", "כמותו"]) ∧
    (adverse e d ≠ e ↔ e = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 41).take 8 = ["אם", "שגורה", "תפלתי", "בפי", "יודע", "אני", "שהוא", "מקובל"] ∧
     (words.drop 49).take 6 = ["ואם", "לאו", "יודע", "אני", "שהוא", "מטורף:"]) ∧
    ((acceptedSign a = !acceptedSign b) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HaninaBenDosaAndTheTwoSigns
