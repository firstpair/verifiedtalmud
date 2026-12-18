import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SpyCalendar
open Catalog

/- SOURCE: Taanit 29a:3–7.
MODELING: Count the mission from the day Moses sent the scouts through the eighth of Av inclusively. Assume a thirty-day Sivan. The day following the eight completed days begins the ninth. Abaye’s full Tammuz is tested against the shorter month. -/

def elapsed (reader : Option Person) (sivanStart avDays : Nat) :=
  (31-sivanStart) + (if reader=some abaye then 30 else 29) + avDays

def departure (p : Person) (before : Nat) :=
  if p=«miriam» then before+7 else before

def attribution3 : List String := ["וכתיב", "(במדבר", "י,", "לג)", "ויסעו", "מהר", "ה'", "דרך", "שלשת", "ימים", "אמר", "רבי", "חמא", "בר", "חנינא", "אותו", "היום", "סרו", "מאחרי", "ה'", "וכתיב", "(במדבר", "יא,", "ד)", "והאספסוף", "אשר", "בקרבו", "התאוו", "תאוה", "וישובו", "ויבכו", "גם", "בני", "ישראל", "וגו'", "וכתיב", "(במדבר", "יא,", "כ)", "עד", "חדש", "ימים", "וגו'", "דהוו", "להו", "עשרין", "ותרתין", "בסיון"]
def attribution7 : List String := ["וכתיב", "(במדבר", "יד,", "א)", "ותשא", "כל", "העדה", "ויתנו", "את", "קולם", "ויבכו", "העם", "בלילה", "ההוא", "אמר", "רבה", "אמר", "ר'", "יוחנן", "(אותו", "היום", "ערב)", "תשעה", "באב", "היה", "אמר", "להם", "הקב\"ה", "אתם", "בכיתם", "בכיה", "של", "חנם", "ואני", "קובע", "לכם", "בכיה", "לדורות"]

def participant (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((attribution3.drop 12).take 3 = ["חמא", "בר", "חנינא"]) else
  if p = «rabbah-b-nachmani» then decide ((attribution7.drop 14).take 2 = ["אמר", "רבה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution7.drop 18).take 1 = ["יוחנן"]) else
  false

theorem twoCounts (d : Nat) : (participant «rabbi-hama-b-r-hanina» = true ∧
     participant «rabbah-b-nachmani» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((elapsed (some abaye) 29 d = 40 ↔ d=8) ∧ (elapsed none 29 d = 40 ↔ d=9)) := by
  refine ⟨by decide, ?_⟩
  simp [elapsed]; omega

theorem offset (s a : Nat) (h : s≤29) : (participant «rabbi-hama-b-r-hanina» = true ∧
     participant «rabbah-b-nachmani» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (elapsed (some abaye) (s+1) a = elapsed none s a) := by
  refine ⟨by decide, ?_⟩
  simp [elapsed]; omega

theorem link (s : Nat) : (participant «rabbi-hama-b-r-hanina» = true ∧
     participant «rabbah-b-nachmani» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((elapsed (some abaye) (departure «miriam» s) 8 = 40 ↔ s=22) ∧ (elapsed none (departure «miriam» s) 8 = 40 ↔ s=21)) := by
  refine ⟨by decide, ?_⟩
  simp [elapsed,departure]; omega

end Talmud.SpyCalendar
