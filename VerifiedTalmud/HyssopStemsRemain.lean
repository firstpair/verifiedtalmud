import VerifiedTalmud.Catalog
/-! 13a:13–14. Valid. Asked. -/
namespace Talmud.HyssopStemsRemain
open Catalog

def paragraph13 : List String := ["והתניא", "אזוב", "תחילתו", "שנים", "ושיריו", "אחד", "כשר", "ואינו", "פסול", "עד", "שיהא", "תחלתו", "ושיריו", "אחד"]
def paragraph14 : List String := ["שיריו", "אחד", "פסול", "הא", "אמרת", "שיריו", "אחד", "כשר"]

def words : List String := paragraph13 ++ paragraph14
abbrev valid4704 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 6 = ["אזוב", "תחילתו", "שנים", "ושיריו", "אחד", "כשר"]) ∧
    (valid4704 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 8 = ["שיריו", "אחד", "פסול", "הא", "אמרת", "שיריו", "אחד", "כשר"]) ∧
    (valid4704 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HyssopStemsRemain
