import VerifiedTalmud.Catalog
/-! 134b:22–23. The first flag selects Rabbi Ḥanina ben Antigonus; the second marks a slaughter cut high on the neck. The first flag marks a cut above the ring; the second selects Rabbi Ḥanina ben Antigonus, who testified that it is valid. -/
namespace Talmud.JawCutAboveTheRing
open Catalog

def paragraph22 : List String := ["לא", "קשיא", "הא", "רבנן", "והא", "רבי", "חנינא", "בן", "אנטיגנוס"]
def paragraph23 : List String := ["דתניא", "מוגרמת", "פסולה", "העיד", "רבי", "חנינא", "בן", "אנטיגנוס", "על", "מוגרמת", "שהיא", "כשרה"]

def words : List String := paragraph22 ++ paragraph23
abbrev validSlaughter (aboveRing hanina : Bool) : Bool := !aboveRing || hanina
abbrev throatGoesWithJaw (hanina cutHigh : Bool) : Bool := hanina && cutHigh

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 8).take 1 = ["אנטיגנוס"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 2).take 5 = ["הא", "רבנן", "והא", "רבי", "חנינא"]) ∧
    (throatGoesWithJaw h true = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 12).take 9 = ["העיד", "רבי", "חנינא", "בן", "אנטיגנוס", "על", "מוגרמת", "שהיא", "כשרה"]) ∧
    (validSlaughter true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.JawCutAboveTheRing
