import VerifiedTalmud.Catalog
/-! 56a:3. The flags mark payment of his fee and the same verse being read to both. Rava had not paid, so he heard it as a curse. Abaye had paid, so the same verse became a promise of many children. Who paid is supplied from the preceding narrative. -/
namespace Talmud.BarHedyasTwoReadings
open Catalog

def words : List String := ["אמרי", "ליה", "אקרינן", "(דברים", "כח,", "מא)", "בנים", "ובנות", "תוליד", "וגו'", "לרבא", "אמר", "ליה", "כבישותיה", "לאביי", "א\"ל", "בנך", "ובנתך", "נפישי", "ומינסבן", "בנתך", "לעלמא", "ומדמיין", "באפך", "כדקא", "אזלן", "בשביה"]

abbrev favorable (paid sameVerse : Bool) : Bool := paid && sameVerse

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 10).take 2 = ["לרבא", "אמר"]) else
  if p = «abaye» then decide ((words.drop 14).take 1 = ["לאביי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 4 = ["לרבא", "אמר", "ליה", "כבישותיה"]) ∧
    (favorable false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 6 = ["בנך", "ובנתך", "נפישי", "ומינסבן", "בנתך", "לעלמא"]) ∧
    (favorable true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BarHedyasTwoReadings
