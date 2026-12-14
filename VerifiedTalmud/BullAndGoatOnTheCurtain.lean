import VerifiedTalmud.Catalog
/-! 53b:13. One upward and seven downward, as the mishna says; the count of eight is arithmetic on those numbers. Each blood is sprinkled once upward and seven times downward on the curtain; two bloods give sixteen. The later mixing of the two bloods for the golden altar is not counted. -/
namespace Talmud.BullAndGoatOnTheCurtain
open Catalog

def words : List String := ["והזה", "ממנו", "על", "הפרוכת", "שכנגד", "הארון", "מבחוץ", "אחת", "למעלה", "ושבע", "למטה", "ולא", "היה", "מתכוון", "וכו'", "וכך", "היה", "מונה", "וכו'", "נטל", "דם", "השעיר", "והניח", "דם", "הפר", "והזה", "ממנו", "על", "הפרוכת", "שכנגד", "הארון", "מבחוץ", "אחת", "למעלה", "ושבע", "למטה", "וכו'", "עירה", "דם", "הפר", "לתוך", "דם", "השעיר", "ונתן", "את", "המלא", "בריקן"]

abbrev perBlood (up down : Nat) := up + down
abbrev curtainTotal (bloods : Nat) := bloods * perBlood 1 7

theorem textualCase (u : Nat) :
    ((words.drop 0).take 11 = ["והזה", "ממנו", "על", "הפרוכת", "שכנגד", "הארון", "מבחוץ", "אחת", "למעלה", "ושבע", "למטה"]) ∧
    (u = 1 → perBlood u 7 = 8) := by
  refine ⟨by decide, ?_⟩
  unfold perBlood
  omega

theorem consequence (b : Nat) :
    ((words.drop 19).take 6 = ["נטל", "דם", "השעיר", "והניח", "דם", "הפר"]) ∧
    (b = 2 → curtainTotal b = 16) := by
  refine ⟨by decide, ?_⟩
  unfold curtainTotal perBlood
  omega

end Talmud.BullAndGoatOnTheCurtain
