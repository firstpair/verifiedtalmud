import VerifiedTalmud.Catalog
/-! 27a:1–2. Fit drop. Presumed fit. -/
namespace Talmud.MarryDaughterOfSimilar
open Catalog

def paragraph1 : List String := ["דומה", "ואל", "ישא", "בת", "דומה", "שזו", "באה", "מטיפה", "כשרה", "וזו", "באה", "מטיפה", "פסולה"]
def paragraph2 : List String := ["ור'", "יוחנן", "אמר", "ישא", "אדם", "בת", "דומה", "ואל", "ישא", "דומה", "שזו", "עומדת", "בחזקת", "כשרות", "וזו", "אינה", "עומדת", "בחזקת", "כשרות"]

def words : List String := paragraph1 ++ paragraph2
abbrev views5378 : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["ור'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 4 = ["שזו", "באה", "מטיפה", "כשרה"]) ∧
    (views5378 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 4 = ["שזו", "עומדת", "בחזקת", "כשרות"]) ∧
    (views5378 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarryDaughterOfSimilar
