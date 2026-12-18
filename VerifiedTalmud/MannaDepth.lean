import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MannaDepth
open Catalog
set_option autoImplicit false

/-! Yoma 76a:5–10. Formalize the numerical reasoning in the
derashah. These assumptions describe a textual analogy, not a
physical model of precipitation. -/
def attribution5 : List String := ["וכבר", "היה", "רבי", "טרפון", "ורבי", "ישמעאל", "וזקנים", "יושבין", "ועוסקין", "בפרשת", "המן", "והיה", "רבי", "אלעזר", "המודעי", "יושב", "ביניהן", "נענה", "רבי", "אלעזר", "המודעי", "ואמר", "מן", "שירד", "להן", "לישראל", "היה", "גבוה", "ששים", "אמה", "אמר", "לו", "רבי", "טרפון", "מודעי", "עד", "מתי", "אתה", "מגבב", "דברים", "ומביא", "עלינו"]
def attribution9 : List String := ["תניא", "איסי", "בן", "יהודה", "אומר", "מן", "שירד", "להם", "לישראל", "היה", "מתגבר", "ועולה", "עד", "שרואין", "אותו", "כל", "מלכי", "מזרח", "ומערב", "שנאמר", "(תהלים", "כג,", "ה)", "תערוך", "לפני", "שלחן", "נגד", "צוררי", "[וגו'", "כוסי", "רויה]", "אמר", "אביי", "ש\"מ", "כסא", "דדוד", "לעלמא", "דאתי", "מאתן", "ועשרין", "וחד", "לוגא", "מחזיק", "שנא'", "כוסי", "רויה", "רויה", "בגימטריא", "הכי", "הוי"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-hamodai» then decide ((attribution5.drop 11).take 4 = ["והיה", "רבי", "אלעזר", "המודעי"]) else
  if p = «rabbi-tarfon» then decide ((attribution5.drop 30).take 4 = ["אמר", "לו", "רבי", "טרפון"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution5.drop 4).take 2 = ["ורבי", "ישמעאל"]) else
  if p = «issi-b-yehudah» then decide ((attribution9.drop 1).take 3 = ["איסי", "בן", "יהודה"]) else
  if p = «abaye» then decide ((attribution9.drop 31).take 2 = ["אמר", "אביי"]) else
  if p = «king-david» then decide ((attribution9.drop 35).take 1 = ["דדוד"]) else
  false

theorem uneven_terrain (low high clearance : Nat) (h : low < high) :
    (participant «rabbi-elazar-hamodai» = true ∧
     participant «rabbi-tarfon» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (¬ ∃ surface, surface = low + clearance ∧ surface = high + clearance) := by
  refine ⟨by decide, ?_⟩
  omega

theorem valley_depth (low high surface : Nat) (terrain : low ≤ high)
    (cover : surface = high + 15) :
    (participant «rabbi-elazar-hamodai» = true) ∧
    (surface - low = (high - low) + 15 ∧ (surface - low = 15 ↔ low = high)) := by
  refine ⟨by decide, ?_⟩
  omega

/-- Model the objector's refusal to infer proportionality
from opening sizes alone by leaving the two unit depths free.
Do not ascribe any alternative depth to Rabbi Tarfon. -/
inductive Reading where | analogy | question

def speaker : Reading → Person
  | .analogy => «rabbi-elazar-hamodai»
  | .question => «rabbi-tarfon»

def constraints (v : Reading) (flood manna : Nat) :=
  v = .analogy → flood = manna

/-- Express depths in half cubits so the common contribution of
each of the two windows is integral. -/
def scenario (v : Reading) (height : Nat) :=
  ∃ f m : Nat, 2*f = 30 ∧ 8*m = 2*height ∧ constraints v f m

def cupValue : Char → Nat
  | 'ר' => 200
  | 'ו' => 6
  | 'י' => 10
  | 'ה' => 5
  | _ => 0

theorem forced_height (v : Reading) (h : speaker v = «rabbi-elazar-hamodai») (z : Nat) :
    (participant «issi-b-yehudah» = true ∧
     participant «abaye» = true ∧
     participant «king-david» = true ∧
     (attribution9.drop 38).take 4 = ["מאתן","ועשרין","וחד","לוגא"] ∧
     attribution9[46]? = some "רויה" ∧ ("רויה".toList.map cupValue).sum = 221) ∧
    (scenario v z ↔ z = 60) := by
  refine ⟨by decide, ?_⟩
  cases v <;> simp [speaker,«rabbi-elazar-hamodai»,«rabbi-tarfon»] at h
  constructor
  · rintro ⟨f,m,x,y,k⟩
    have := k rfl
    omega
  · rintro rfl
    exact ⟨15,15,rfl,rfl,fun _ => rfl⟩

theorem objection (v : Reading) (h : speaker v = «rabbi-tarfon») :
    (participant «rabbi-elazar-hamodai» = true ∧
     participant «rabbi-tarfon» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «issi-b-yehudah» = true ∧
     participant «abaye» = true ∧
     participant «king-david» = true) ∧
    (scenario v 60 ∧ scenario v 64) := by
  refine ⟨by decide, ?_⟩
  cases v <;> simp [speaker,«rabbi-elazar-hamodai»,«rabbi-tarfon»] at h
  exact ⟨⟨15,15,rfl,rfl,by simp [constraints]⟩,⟨15,16,rfl,rfl,by simp [constraints]⟩⟩

theorem infer_analogy (v : Reading) :
    (participant «rabbi-elazar-hamodai» = true ∧
     participant «rabbi-tarfon» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «issi-b-yehudah» = true ∧
     participant «abaye» = true ∧
     participant «king-david» = true) ∧
    ((∀ z, scenario v z → z = 60) ↔ speaker v = «rabbi-elazar-hamodai») := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro k
    cases v
    · rfl
    · have := k 64 (objection .question rfl).2.2
      omega
  · exact fun h z => (forced_height v h z).2.mp

theorem equal_numbers (openings flood manna : Nat) (nonzero : 0 < openings)
    (proportion : openings * manna = openings * (4 * flood)) :
    (participant «rabbi-elazar-hamodai» = true) ∧
    (manna = 4 * flood) := by
  refine ⟨by decide, ?_⟩
  exact Nat.eq_of_mul_eq_mul_left nonzero proportion

end Talmud.MannaDepth
