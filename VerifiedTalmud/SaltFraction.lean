import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SaltFraction
open Catalog

/- SOURCE: Shabbat 108b:6.
MODELING: Use common additive measures and read Abaye’s proportions as an exact ratio. Do not extrapolate a physical flotation law or a practical ruling. -/

def ratio (p : Person) (salt water : Nat) := p=abaye ∧ 0<water ∧ salt=2*water

def attribution6 : List String := ["תני", "רבי", "יהודה", "בר", "חביבא", "אין", "עושין", "מי", "מלח", "עזין", "מאי", "מי", "מלח", "עזין", "רבה", "ורב", "יוסף", "בר", "אבא", "דאמרי", "תרווייהו", "כל", "שהביצה", "צפה", "בהן", "וכמה", "אמר", "אביי", "תרי", "תילתי", "מילחא", "ותילתא", "מיא"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-haviva» then decide ((attribution6.drop 1).take 4 = ["רבי", "יהודה", "בר", "חביבא"]) else
  if p = «rabbah-b-nachmani» then decide ((attribution6.drop 14).take 1 = ["רבה"]) else
  if p = «rebbi-yose-b-rebbi-abba» then decide ((attribution6.drop 15).take 4 = ["ורב", "יוסף", "בר", "אבא"]) else
  false

theorem recover (s w : Nat) (h : ratio abaye s w) : (participant «rav-yehudah-b-haviva» = true ∧
     participant «rabbah-b-nachmani» = true ∧
     participant «rebbi-yose-b-rebbi-abba» = true) ∧
    ((s+w)/3=w ∧ (s+w)%3=0 ∧ 2*((s+w)/3)=s) := by
  refine ⟨by decide, ?_⟩
  unfold ratio at *
  grind

theorem extend (s w a b : Nat) (h : ratio abaye s w) : (participant «rav-yehudah-b-haviva» = true ∧
     participant «rabbah-b-nachmani» = true ∧
     participant «rebbi-yose-b-rebbi-abba» = true) ∧
    (ratio abaye (s+a) (w+b) ↔ a=2*b) := by
  refine ⟨by decide, ?_⟩
  unfold ratio at *
  grind

end Talmud.SaltFraction
