import VerifiedTalmud.Catalog
/-! 55a:1–2. The flag records whether a moving tent counts as a tent. On the second explanation both hold the decree concerns the soil, and they differ only on this point. If a moving tent counts as a tent, the chest shields him from the soil. -/
namespace Talmud.MovingTentInGentileLand
open Catalog

def paragraph1 : List String := ["לימא", "כתנאי", "הנכנס", "לארץ", "העמים", "בשידה", "תיבה", "ומגדל", "רבי", "מטמא", "ורבי", "יוסי", "ברבי", "יהודה", "מטהר", "מאי", "לאו", "רבי", "סבר", "משום", "אוירא", "ור'", "יוסי", "בר'", "יהודה", "סבר", "משום", "גושא"]
def paragraph2 : List String := ["לא", "דכולי", "עלמא", "משום", "גושא", "מר", "סבר", "אהל", "זרוק", "שמיה", "אהל", "ומר", "סבר", "לא", "שמיה", "אהל"]

def words : List String := paragraph1 ++ paragraph2
abbrev impureIn (movingTentCounts : Bool) := !movingTentCounts

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 8).take 2 = ["רבי", "מטמא"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 11).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 8).take 7 = ["רבי", "מטמא", "ורבי", "יוסי", "ברבי", "יהודה", "מטהר"]) ∧
    (impureIn m ≠ impureIn (!m)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 35).take 4 = ["אהל", "זרוק", "שמיה", "אהל"]) ∧
    (impureIn t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MovingTentInGentileLand
