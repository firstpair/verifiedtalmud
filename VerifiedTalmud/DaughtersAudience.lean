import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DaughtersAudience
open Catalog

/- SOURCE: Bava Batra 119b:5–7.
MODELING: Compare only three stations of the transposed reading with Abba Hanan’s report of one joint appearance. Use ordered encounter slots. -/

def serial (assembly : Nat) (eleazar : Nat) (mosesTime : Nat) := assembly<eleazar ∧ eleazar<mosesTime

def together (p : Person) (assembly : Nat) (eleazar : Nat) (mosesTime : Nat) := p=«abba-hanan» ∧ assembly=eleazar ∧ eleazar=mosesTime

def attribution5 : List String := ["(במדבר", "כז,", "ב)", "ותעמדנה", "לפני", "משה", "ולפני", "אלעזר", "הכהן", "ולפני", "הנשיאים", "וכל", "העדה", "אפשר", "עמדו", "לפני", "משה", "כו'", "ולא", "אמרו", "להן", "דבר", "ועמדו", "לפני", "הנשיאים", "וכל", "העדה"]
def attribution6 : List String := ["אלא", "סרס", "המקרא", "ודרשהו", "דברי", "רבי", "יאשיה", "אבא", "חנן", "אמר", "משום", "רבי", "אליעזר", "בבית", "המדרש", "היו", "יושבין", "והלכו", "ועמדו", "להן", "לפני", "כולן"]

def participant (p : Person) : Bool :=
  if p = «elazar» then decide ((attribution5.drop 6).take 3 = ["ולפני", "אלעזר", "הכהן"]) else
  if p = «moses» then decide ((attribution5.drop 5).take 2 = ["משה", "ולפני"]) else
  if p = «rabbi-yoshiah» then decide ((attribution6.drop 5).take 2 = ["רבי", "יאשיה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution6.drop 11).take 2 = ["רבי", "אליעזר"]) else
  false

theorem shortInterval (assembly : Nat) (eleazar : Nat) (mosesTime : Nat) : (participant «elazar» = true ∧
     participant «moses» = true ∧
     participant «rabbi-yoshiah» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (mosesTime<assembly+2 → (serial assembly eleazar mosesTime ∨ together «abba-hanan» assembly eleazar mosesTime → mosesTime=assembly ∧ eleazar=assembly)) := by
  refine ⟨by decide, ?_⟩
  unfold serial together at *
  grind

theorem unexplainedDelay (assembly : Nat) (eleazar : Nat) (mosesTime : Nat) : (participant «elazar» = true ∧
     participant «moses» = true ∧
     participant «rabbi-yoshiah» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (mosesTime=assembly+1 → ¬serial assembly eleazar mosesTime ∧ ¬together «abba-hanan» assembly eleazar mosesTime) := by
  refine ⟨by decide, ?_⟩
  unfold serial together at *
  grind

end Talmud.DaughtersAudience
