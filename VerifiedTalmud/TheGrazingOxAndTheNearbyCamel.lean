import VerifiedTalmud.Catalog
/-! 93a:6. The opening opinion declines certainty in both ox cases even with the dead animal nearby. Aḥa accepts certainty in this particular case. The speaker in this baraita is left distinct from the catalog’s Talmudic Rav Aḥa. The comparison concerns the reported examples alone. -/
namespace Talmud.TheGrazingOxAndTheNearbyCamel
open Catalog

def words : List String := ["לימא", "כתנאי", "שור", "שהיה", "רועה", "ונמצא", "שור", "הרוג", "בצדו", "אע\"פ", "שזה", "מנוגח", "וזה", "מועד", "ליגח", "זה", "מנושך", "וזה", "מועד", "לישוך", "אין", "אומרים", "בידוע", "שזה", "נגחו", "וזה", "נשכו", "רבי", "אחא", "אומר", "גמל", "האוחר", "בין", "הגמלים", "ונמצא", "גמל", "הרוג", "בצדו", "בידוע", "שזה", "הרגו"]

inductive Evidence where | goring | biting | camel deriving DecidableEq
abbrev certain (e : Evidence) := decide (e = .camel)

theorem textualCase  :
    ((words.drop 15).take 5 = ["זה", "מנושך", "וזה", "מועד", "לישוך"] ∧
     (words.drop 20).take 7 = ["אין", "אומרים", "בידוע", "שזה", "נגחו", "וזה", "נשכו"]) ∧
    (certain .goring = false ∧ certain .biting = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 7 = ["רבי", "אחא", "אומר", "גמל", "האוחר", "בין", "הגמלים"] ∧
     (words.drop 38).take 3 = ["בידוע", "שזה", "הרגו"]) ∧
    (certain .camel = true ∧ certain .camel ≠ certain .goring) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheGrazingOxAndTheNearbyCamel
