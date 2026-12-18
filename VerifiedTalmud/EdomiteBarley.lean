import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EdomiteBarley
open Catalog

/- SOURCE: Ketubot 64b:17.
MODELING: Model the local doubled allotment on the explanation of Yose's remark, not a universal ban outside Edom. -/

def ratio (p : Person) (wheat : Nat) (barley : Nat) := p=«rabbi-yose-b-chalafta» ∧ 0<wheat ∧ barley=2*wheat

def attribution17 : List String := ["אמר", "רבי", "יוסי", "לא", "פסק", "שעורין", "וכו':", "אלא", "באדום", "הוא", "דאכלין", "שעורים", "בכולי", "עלמא", "לא", "אכלי", "ה\"ק", "לא", "פסק", "שעורים", "כפלים", "בחטין", "אלא", "רבי", "ישמעאל", "שהיה", "סמוך", "לאדום", "מפני", "ששעורין", "אדומיות", "רעות", "הן:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution17.drop 23).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem balance (wheat : Nat) (barley : Nat) : (participant «rabbi-yishmael-b-elisha» = true) ∧
    (ratio «rabbi-yose-b-chalafta» wheat barley → barley-wheat=wheat ∧ 3*(barley-wheat)=barley+wheat) := by
  refine ⟨by decide, ?_⟩
  unfold ratio at *
  grind

theorem changingScale (wheat : Nat) (barley : Nat) : (participant «rabbi-yishmael-b-elisha» = true) ∧
    (ratio «rabbi-yose-b-chalafta» wheat barley → ∀ a b : Nat, ratio «rabbi-yose-b-chalafta» a b → (wheat<a ↔ barley<b) ∧ b-barley=2*(a-wheat)) := by
  refine ⟨by decide, ?_⟩
  unfold ratio at *
  grind

end Talmud.EdomiteBarley
