import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SinewSpan
open Catalog
set_option autoImplicit false

def span (p : Person) (s d : Nat) := p=«abaye» ∧ (s+4=d)

def attribution14 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "צומת", "הגידים", "שאמרו", "מקום", "שהגידין", "צומתין", "ועד", "כמה", "א\"ל", "ההוא", "מדרבנן", "ורב", "יעקב", "שמיה", "כי", "הוינן", "בי", "רב", "יהודה", "אמר", "לן", "שמעו", "מני", "מלתא", "דמגברא", "רבה", "שמיע", "לי", "ומנו", "שמואל", "צומת", "הגידין", "שאמרו", "מקום", "שהגידין", "צומתין", "בו", "וממקום", "שצומתין", "עד", "מקום", "שמתפשטין"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution14.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((attribution14.drop 4).take 3 = ["שמואל", "צומת", "הגידים"]) else
  if p = «rav-yaakov-chullin-76a» then decide ((attribution14.drop 16).take 2 = ["ורב", "יעקב"]) else
  false

theorem overlap (s d t : Nat) (x : span «abaye» s d) (y : s≤t) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-yaakov-chullin-76a» = true) ∧
    (t<d ↔ t-s<4) := by
  refine ⟨by decide, ?_⟩
  unfold span at *
  grind

theorem touch (s d t : Nat) (x : span «abaye» s d) (y : span «abaye» d t) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-yaakov-chullin-76a» = true) ∧
    (t=s+8 ∧ ¬span «abaye» s t) := by
  refine ⟨by decide, ?_⟩
  unfold span at *
  grind

end Talmud.SinewSpan
