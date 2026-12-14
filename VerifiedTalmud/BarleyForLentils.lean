import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 60b:20–21. The flag marks a king. The question is reported in the name of the Rabbis or of Rabba bar Mari. The first flag marks taking another’s property. The second marks a king. -/
namespace Talmud.BarleyForLentils
open Catalog

def paragraph20 : List String := ["ורבנן", "ואיתימא", "רבה", "בר", "מרי", "אמרו", "גדישים", "דשעורין", "דישראל", "הוו", "וגדישין", "דעדשים", "דפלשתים", "וקא", "מיבעיא", "להו", "מהו", "ליטול", "גדישין", "של", "שעורין", "דישראל", "ליתן", "לפני", "בהמתו", "על", "מנת", "לשלם", "גדישין", "של", "עדשים", "דפלשתים"]
def paragraph21 : List String := ["שלחו", "ליה", "(יחזקאל", "לג,", "טו)", "חבול", "ישיב", "רשע", "גזילה", "ישלם", "אע\"פ", "שגזילה", "משלם", "רשע", "הוא", "אבל", "אתה", "מלך", "אתה", "ומלך", "פורץ", "לעשות", "לו", "דרך", "ואין", "מוחין", "בידו"]

def words : List String := paragraph20 ++ paragraph21
abbrev mayTake (king : Bool) := king
abbrev wicked (takes king : Bool) := takes && !king

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-mari» then decide ((words.drop 2).take 3 = ["רבה", "בר", "מרי"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbah-b-mari» = true ∧
     (words.drop 25).take 7 = ["על", "מנת", "לשלם", "גדישין", "של", "עדשים", "דפלשתים"]) ∧
    (mayTake k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (t k : Bool) :
    (inPassage «rabbah-b-mari» = true ∧
     (words.drop 43).take 4 = ["שגזילה", "משלם", "רשע", "הוא"] ∧
     (words.drop 51).take 8 = ["ומלך", "פורץ", "לעשות", "לו", "דרך", "ואין", "מוחין", "בידו"]) ∧
    (wicked t k = true ↔ t = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases k <;> decide

end Talmud.BarleyForLentils
