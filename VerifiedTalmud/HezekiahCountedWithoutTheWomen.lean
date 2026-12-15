import VerifiedTalmud.Catalog
/-! 12b:11. i is the number of impure men and m the number of men; the model assumes as many women as men, all pure, and some men pure. Counting the women as obligated, the impure are a minority, and a minority is deferred to the second Pesaḥ. When the women are only permitted, not obligated, only the men count; the impure men are then a majority (more than half of m), and a majority is not deferred. -/
namespace Talmud.HezekiahCountedWithoutTheWomen
open Catalog

def words : List String := ["מעיקרא", "סבר", "נשים", "בראשון", "חובה", "דהוו", "מיעוטן", "טמאים", "ומיעוטן", "מידחו", "לפסח", "שני", "ולבסוף", "סבר", "נשים", "בראשון", "רשות", "דהוו", "להו", "טמאים", "רובא", "ורובא", "לא", "מדחו", "לפסח", "שני:"]

abbrev deferred (impure total : Nat) : Prop := 2 * impure < total

theorem textualCase (i m : Nat) :
    ((words.drop 0).take 12 = ["מעיקרא", "סבר", "נשים", "בראשון", "חובה", "דהוו", "מיעוטן", "טמאים", "ומיעוטן", "מידחו", "לפסח", "שני"]) ∧
    (i < m → deferred i (2 * m)) := by
  refine ⟨by decide, ?_⟩
  unfold deferred
  omega

theorem consequence (i m : Nat) :
    ((words.drop 12).take 12 = ["ולבסוף", "סבר", "נשים", "בראשון", "רשות", "דהוו", "להו", "טמאים", "רובא", "ורובא", "לא", "מדחו"]) ∧
    (m < 2 * i → ¬ deferred i m) := by
  refine ⟨by decide, ?_⟩
  unfold deferred
  omega

end Talmud.HezekiahCountedWithoutTheWomen
