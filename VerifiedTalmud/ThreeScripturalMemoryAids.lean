import VerifiedTalmud.Catalog
/-! 29a:5. The same cue introduces three scriptural associations in this historical text. The count concerns the literary form only. The first citation is Psalms. Both later citations are Genesis, ending with the image of the pitcher on the shoulder. -/
namespace Talmud.ThreeScripturalMemoryAids
open Catalog

def words : List String := ["לליבא", "בחמרא", "וסימנך", "(תהלים", "קד,", "טו)", "ויין", "ישמח", "לבב", "אנוש", "לרוחא", "במיא", "וסימנך", "(בראשית", "א,", "ב)", "ורוח", "אלהים", "מרחפת", "על", "פני", "המים", "לכודא", "בשיכרא", "וסימנך", "(בראשית", "כד,", "טו)", "וכדה", "על", "שכמה"]

abbrev cues151 := words.filter (· == "וסימנך")
abbrev final151 := words.drop (words.length - 3)

theorem textualCase  :
    ((words.drop 0).take 3 = ["לליבא", "בחמרא", "וסימנך"] ∧
     (words.drop 10).take 3 = ["לרוחא", "במיא", "וסימנך"] ∧
     (words.drop 22).take 3 = ["לכודא", "בשיכרא", "וסימנך"]) ∧
    (cues151.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["ויין", "ישמח", "לבב", "אנוש"] ∧
     (words.drop 16).take 6 = ["ורוח", "אלהים", "מרחפת", "על", "פני", "המים"] ∧
     (words.drop 28).take 3 = ["וכדה", "על", "שכמה"]) ∧
    ((words.filter (· == "(בראשית")).length = 2 ∧ final151 = ["וכדה","על","שכמה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeScripturalMemoryAids
