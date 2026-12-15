import VerifiedTalmud.Catalog
/-! 31a:17. The count must be four and no other fruit can replace the etrog. The flag tests substitution independently of number. For a slightly dried etrog both views permit it. Only complete dryness divides them. Substitution still fails the separate species requirement. -/
namespace Talmud.FourSpeciesAndTheDryEtrog
open Catalog

def words : List String := ["ובאתרוג", "מי", "בעי", "רבי", "יהודה", "הדר", "והתניא", "ארבעת", "מינין", "שבלולב", "כשם", "שאין", "פוחתין", "מהן", "כך", "אין", "מוסיפין", "עליהן", "לא", "מצא", "אתרוג", "לא", "יביא", "לא", "פריש", "ולא", "רמון", "ולא", "דבר", "אחר", "כמושין", "כשרין", "יבשין", "פסולין", "ר'", "יהודה", "אומר", "אף", "יבשין"]

abbrev properSet (count : Nat) (substitute : Bool) := decide (count = 4) && !substitute
abbrev dryAccepted (yehuda fullyDry : Bool) := yehuda || !fullyDry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 8 = ["כשם", "שאין", "פוחתין", "מהן", "כך", "אין", "מוסיפין", "עליהן"] ∧
     (words.drop 18).take 9 = ["לא", "מצא", "אתרוג", "לא", "יביא", "לא", "פריש", "ולא", "רמון"]) ∧
    (properSet n false = true ↔ n = 4) := by
  refine ⟨by decide, ?_⟩
  simp [properSet]

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 4 = ["כמושין", "כשרין", "יבשין", "פסולין"] ∧
     (words.drop 34).take 5 = ["ר'", "יהודה", "אומר", "אף", "יבשין"]) ∧
    ((dryAccepted true d ≠ dryAccepted false d ↔ d = true) ∧ properSet 4 true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FourSpeciesAndTheDryEtrog
