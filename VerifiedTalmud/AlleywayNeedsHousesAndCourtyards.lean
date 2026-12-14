import VerifiedTalmud.Catalog
/-! 73b:17–18. The first flag says the alleyway has a side post or cross beam; the second that houses open into courtyards that open into it. Rav requires both. Rav’s statement: a side post or cross beam permits it only with houses and courtyards opening into it. -/
namespace Talmud.AlleywayNeedsHousesAndCourtyards
open Catalog

def paragraph17 : List String := ["אלא", "טעמא", "דרב", "דקא", "סבר", "אין", "מבוי", "ניתר", "בלחי", "וקורה", "עד", "שיהו", "בתים", "וחצירות", "פתוחים", "לתוכו"]
def paragraph18 : List String := ["גופא", "אמר", "רב", "אין", "מבוי", "ניתר", "בלחי", "וקורה"]

def words : List String := paragraph17 ++ paragraph18
abbrev alleywayPermitted (postOrBeam housesAndCourtyardsOpen : Bool) : Bool := postOrBeam && housesAndCourtyardsOpen

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 17).take 3 = ["אמר", "רב", "אין"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 10).take 6 = ["עד", "שיהו", "בתים", "וחצירות", "פתוחים", "לתוכו"]) ∧
    (alleywayPermitted p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 17).take 7 = ["אמר", "רב", "אין", "מבוי", "ניתר", "בלחי", "וקורה"]) ∧
    (alleywayPermitted true true = true ∧ alleywayPermitted false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AlleywayNeedsHousesAndCourtyards
