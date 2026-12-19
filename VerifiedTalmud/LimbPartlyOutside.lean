import VerifiedTalmud.Catalog
/-! 85b:4–6. To bone. Inside. -/
namespace Talmud.LimbPartlyOutside
open Catalog

def paragraph4 : List String := ["הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "בנגררין:"]
def paragraph5 : List String := ["מתני׳", "אבר", "שיצא", "מקצתו", "חותך", "עד", "שמגיע", "לעצם", "וקולף", "עד", "שמגיע", "לפרק", "וחותך", "ובמוקדשין", "קוצץ", "בקופיץ", "שאין", "בו", "משום", "שבירת", "העצם"]
def paragraph6 : List String := ["מן", "האגף", "ולפנים", "כלפנים", "מן", "האגף", "ולחוץ", "כלחוץ", "החלונות", "ועובי", "החומה", "כלפנים:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev inside5080 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 4 = ["חותך", "עד", "שמגיע", "לעצם"]) ∧
    (inside5080 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 4 = ["החלונות", "ועובי", "החומה", "כלפנים:"]) ∧
    (inside5080 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LimbPartlyOutside
