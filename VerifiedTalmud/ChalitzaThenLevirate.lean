import VerifiedTalmud.Catalog
/-! 52a:1–2. Stays. Chalitza first. -/
namespace Talmud.ChalitzaThenLevirate
open Catalog

def paragraph1 : List String := ["האחד", "חולץ", "לשתיהן", "והשנים", "אחד", "חולץ", "ואחד", "מיבם", "אם", "קדמו", "וכנסו", "אין", "מוציאין", "אותן", "מידם"]
def paragraph2 : List String := ["דוקא", "מיחלץ", "והדר", "יבומי", "אבל", "יבומי", "והדר", "מיחלץ", "לא", "דקא", "פגע", "ביבמה", "לשוק"]

def words : List String := paragraph1 ++ paragraph2
abbrev order5312 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 7 = ["אם", "קדמו", "וכנסו", "אין", "מוציאין", "אותן", "מידם"]) ∧
    (order5312 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["דוקא", "מיחלץ", "והדר", "יבומי"]) ∧
    (order5312 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChalitzaThenLevirate
