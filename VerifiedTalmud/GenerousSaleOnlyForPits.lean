import VerifiedTalmud.Catalog
/-! 82b:5–6. Rabbi Akiva says a seller sells generously, so the buyer’s branches would not be trimmed; the flags mark his view and land-weakening sales. He said it of a pit and cistern, which do not weaken the land; a tree does, so the seller is not presumed generous. -/
namespace Talmud.GenerousSaleOnlyForPits
open Catalog

def paragraph5 : List String := ["ממאי", "מדקתני", "הגדילו", "ישפה", "ואי", "ס\"ד", "רבי", "עקיבא", "היא", "אמאי", "ישפה", "האמר", "מוכר", "בעין", "יפה", "מוכר"]
def paragraph6 : List String := ["א\"ל", "אימור", "דא\"ר", "עקיבא", "גבי", "בור", "ודות", "דלא", "מכחשי", "ארעא", "גבי", "אילן", "מי", "שמעת", "ליה"]

def words : List String := paragraph5 ++ paragraph6
abbrev generous (akivaView weakensLand : Bool) : Bool := akivaView && !weakensLand

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 6).take 3 = ["רבי", "עקיבא", "היא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 11).take 5 = ["האמר", "מוכר", "בעין", "יפה", "מוכר"]) ∧
    (generous true false = true ∧ generous false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 20).take 6 = ["גבי", "בור", "ודות", "דלא", "מכחשי", "ארעא"]) ∧
    (generous true true = false ∧ generous a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GenerousSaleOnlyForPits
