import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 9b:6–8. A reported sign need not be a sufficient condition. Treat Ulla’s observation as a counterexample to a universal guarantee. -/
namespace Talmud.RainSignLimits
open Catalog

def sign (p : Person) := p = «rabbi-yochanan-b-napacha»
def episode (p : Person) : Option (Bool × Bool) := if p = «ulla» then some (true,false) else none
def compatible (rule : Bool → Bool → Prop) (p : Person) :=
  ∀ a b, episode p = some (a,b) → rule a b
def attribution6 : List String := ["מאי", "ה'", "עושה", "חזיזים", "א\"ר", "יוסי", "(בר)", "חנינא", "מלמד", "שכל", "צדיק", "וצדיק", "הקב\"ה", "עושה", "לו", "חזיז", "בפני", "עצמו", "מאי", "חזיזים", "אמר", "רב", "יהודה", "פורחות", "אמר", "רבי", "יוחנן", "סימן", "למטר", "פורחות", "מאי", "פורחות", "אמר", "רב", "פפא", "עיבא", "קלישא", "תותי", "עיבא", "סמיכתא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((attribution6.drop 5).take 3 = ["יוסי", "(בר)", "חנינא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution6.drop 21).take 2 = ["רב", "יהודה"]) else
  if p = «rav-pappa» then decide ((attribution6.drop 33).take 2 = ["רב", "פפא"]) else
  false

theorem limit : (participant «rabbi-yose-b-chanina» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-pappa» = true) ∧
    (sign «rabbi-yochanan-b-napacha» ∧ ¬ compatible (fun a b => a = true → b = true) «ulla») := by
  refine ⟨by decide, ?_⟩
  refine ⟨rfl,fun h => ?_⟩
  have k := h true false (by decide) rfl
  contradiction
theorem implications (r : Bool → Bool → Prop) : compatible r «ulla» ↔ r true false := by
  constructor
  · exact fun h => h true false (by decide)
  · intro h a b e; simp [episode] at e; grind

end Talmud.RainSignLimits
