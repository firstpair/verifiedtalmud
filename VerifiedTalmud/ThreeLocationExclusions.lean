import VerifiedTalmud.Catalog
/-! 45b:5–6. Compare a qualifying slain person under the broader reading with the Sages’ three location exclusions. Other conditions are held fixed. The concession reported by Rabbi Yose ben Yehudah concerns a failure of the prior slain-person condition. No arrangement of the three location factors can restore it. -/
namespace Talmud.ThreeLocationExclusions
open Catalog

def paragraph5 : List String := ["תנו", "רבנן", "חלל", "ולא", "חנוק", "חלל", "ולא", "מפרפר", "באדמה", "ולא", "טמון", "בגל", "נופל", "ולא", "תלוי", "באילן", "בשדה", "ולא", "צף", "על", "פני", "המים", "ר'", "אלעזר", "אומר", "בכולן", "אם", "היה", "חלל", "עורפין"]
def paragraph6 : List String := ["תניא", "אמר", "רבי", "יוסי", "בר", "יהודה", "אמרו", "לו", "לר\"א", "אי", "אתה", "מודה", "שאם", "היה", "חנוק", "ומוטל", "באשפה", "שאין", "עורפין", "אלמא", "חלל", "ולא", "חנוק", "הכא", "נמי", "באדמה", "ולא", "טמון", "בגל", "נופל", "ולא", "תלוי", "באילן", "בשדה", "ולא", "צף", "על", "גבי", "מים", "ור\"א", "חלל", "יתירא", "כתיב"]

def words : List String := paragraph5 ++ paragraph6
def strict (slain hidden hanging floating : Bool) := slain && !(hidden || hanging || floating)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 32).take 4 = ["רבי", "יוסי", "בר", "יהודה"]) else
  false

theorem textualCase (h t f : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 8).take 4 = ["באדמה", "ולא", "טמון", "בגל"] ∧
     (words.drop 12).take 4 = ["נופל", "ולא", "תלוי", "באילן"] ∧
     (words.drop 16).take 6 = ["בשדה", "ולא", "צף", "על", "פני", "המים"]) ∧
    (strict true h t f ≠ true ↔ h = true ∨ t = true ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> cases f <;> decide

theorem consequence (h t f : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 2).take 3 = ["חלל", "ולא", "חנוק"] ∧
     (words.drop 39).take 3 = ["אי", "אתה", "מודה"]) ∧
    (strict false h t f = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> cases f <;> decide

end Talmud.ThreeLocationExclusions
