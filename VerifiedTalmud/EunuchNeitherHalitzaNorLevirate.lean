import VerifiedTalmud.Catalog
/-! 79b:7–8. The first flag says the brother-in-law is a eunuch, the second that the act was intercourse rather than ḥalitza. A eunuch performs neither; his ḥalitza does not disqualify her. His intercourse is licentious, so it disqualifies her; his ḥalitza does not. -/
namespace Talmud.EunuchNeitherHalitzaNorLevirate
open Catalog

def paragraph7 : List String := ["הסריס", "לא", "חולץ", "ולא", "מייבם", "וכן", "איילונית", "לא", "חולצת", "ולא", "מתייבמת"]
def paragraph8 : List String := ["הסריס", "שחלץ", "ליבמתו", "לא", "פסלה", "בעלה", "פסלה", "מפני", "שהיא", "בעילת", "זנות", "וכן", "איילונית", "שחלצו", "לה", "אחין", "לא", "פסלוה", "בעלוה", "פסלוה", "מפני", "שבעילתה", "בעילת", "זנות:"]

def words : List String := paragraph7 ++ paragraph8
abbrev disqualifiesWidow (eunuch intercourse : Bool) : Bool := !eunuch || intercourse

theorem textualCase  :
    ((words.drop 0).take 5 = ["הסריס", "לא", "חולץ", "ולא", "מייבם"]) ∧
    (disqualifiesWidow true false = false ∧ disqualifiesWidow false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 14).take 8 = ["לא", "פסלה", "בעלה", "פסלה", "מפני", "שהיא", "בעילת", "זנות"]) ∧
    (disqualifiesWidow a b = false ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.EunuchNeitherHalitzaNorLevirate
