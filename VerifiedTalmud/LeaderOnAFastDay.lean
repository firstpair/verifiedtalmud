import VerifiedTalmud.Catalog
/-! 15a:5–6. The first flag stands for sackcloth and fasting, the second for changed deeds. The verse speaks only of the second. All three conditions are needed: an elder practised in prayer, with children, and with an empty house, so that his heart is whole in prayer. -/
namespace Talmud.LeaderOnAFastDay
open Catalog

def paragraph5 : List String := ["הזקן", "שבהן", "אומר", "לפניהן", "דברי", "כבושין", "אחינו", "לא", "נאמר", "באנשי", "נינוה", "וירא", "אלהים", "את", "שקם", "ואת", "תעניתם", "אלא", "(יונה", "ג,", "י)", "וירא", "אלהים", "את", "מעשיהם", "כי", "שבו", "מדרכם", "הרעה", "ובקבלה", "הוא", "אומר", "(יואל", "ב,", "יג)", "וקרעו", "לבבכם", "ואל", "בגדיכם"]
def paragraph6 : List String := ["עמדו", "בתפלה", "מורידין", "לפני", "התיבה", "זקן", "ורגיל", "ויש", "לו", "בנים", "וביתו", "ריקם", "כדי", "שיהא", "לבו", "שלם", "בתפלה"]

def words : List String := paragraph5 ++ paragraph6
abbrev accepted (sackclothAndFast deedsChanged : Bool) := deedsChanged
abbrev fitLeader (elderAndPractised hasChildren emptyHouse : Bool) := elderAndPractised && hasChildren && emptyHouse

theorem textualCase (s : Bool) :
    ((words.drop 21).take 8 = ["וירא", "אלהים", "את", "מעשיהם", "כי", "שבו", "מדרכם", "הרעה"]) ∧
    (accepted s false = false ∧ accepted s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e c h : Bool) :
    ((words.drop 44).take 7 = ["זקן", "ורגיל", "ויש", "לו", "בנים", "וביתו", "ריקם"]) ∧
    (fitLeader e c h = true ↔ e = true ∧ c = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases c <;> cases h <;> decide

end Talmud.LeaderOnAFastDay
