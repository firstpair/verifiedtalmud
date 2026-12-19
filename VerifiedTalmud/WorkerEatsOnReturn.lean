import VerifiedTalmud.Catalog
/-! 91b:9–10. Better place. Eat. -/
namespace Talmud.WorkerEatsOnReturn
open Catalog

def paragraph9 : List String := ["מתני׳", "היה", "עושה", "בתאנים", "לא", "יאכל", "בענבים", "בענבים", "לא", "יאכל", "בתאנים", "אבל", "מונע", "את", "עצמו", "עד", "שמגיע", "למקום", "יפות", "ואוכל"]
def paragraph10 : List String := ["וכולן", "לא", "אמרו", "אלא", "בשעת", "מלאכה", "אבל", "משום", "השב", "אבידה", "לבעלים", "אמרו", "פועלין", "אוכלין", "בהליכתן", "מאומן", "לאומן", "ובחזירתן", "מן", "הגת", "ובחמור", "כשהיא", "פורקת"]

def words : List String := paragraph9 ++ paragraph10
abbrev eats5024 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 9 = ["אבל", "מונע", "את", "עצמו", "עד", "שמגיע", "למקום", "יפות", "ואוכל"]) ∧
    (eats5024 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 5 = ["פועלין", "אוכלין", "בהליכתן", "מאומן", "לאומן"]) ∧
    (eats5024 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WorkerEatsOnReturn
