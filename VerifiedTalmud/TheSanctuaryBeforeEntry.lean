import VerifiedTalmud.Catalog
/-! 62b:9. The earlier fragment speaks of bringing and planting the people. The later instruction calls for making a sanctuary and speaks of dwelling among them. Use the interpretation in the surrounding story. Building in the wilderness precedes entry, while the original plan placed construction after entry. The advance spans both intervals. -/
namespace Talmud.TheSanctuaryBeforeEntry
open Catalog

def words : List String := ["מעיקרא", "כתיב", "(שמות", "טו,", "יז)", "תביאמו", "ותטעמו", "ולבסוף", "כתיב", "(שמות", "כה,", "ח)", "ועשו", "לי", "מקדש", "ושכנתי", "בתוכם"]

abbrev early173 := (words.drop 5).take 2
abbrev later173 := words.drop 12

theorem textualCase  :
    ((words.drop 0).take 7 = ["מעיקרא", "כתיב", "(שמות", "טו,", "יז)", "תביאמו", "ותטעמו"] ∧
     (words.drop 7).take 10 = ["ולבסוף", "כתיב", "(שמות", "כה,", "ח)", "ועשו", "לי", "מקדש", "ושכנתי", "בתוכם"]) ∧
    (early173 = ["תביאמו","ותטעמו"] ∧ later173 = ["ועשו","לי","מקדש","ושכנתי","בתוכם"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w e p : Nat) :
    ((words.drop 5).take 2 = ["תביאמו", "ותטעמו"] ∧
     (words.drop 12).take 5 = ["ועשו", "לי", "מקדש", "ושכנתי", "בתוכם"]) ∧
    (w < e → e < p → w < p ∧ p-w = (e-w)+(p-e)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheSanctuaryBeforeEntry
