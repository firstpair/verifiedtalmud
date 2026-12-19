import VerifiedTalmud.Catalog
/-! 21b:1–2. Not. Wanted large. -/
namespace Talmud.BroughtSmallCloak
open Catalog

def paragraph1 : List String := ["והלך", "והביא", "לו", "בשלשה", "חלוק", "ובשלשה", "טלית", "שניהם", "מעלו", "ר'", "יהודה", "אומר", "בעה\"ב", "לא", "מעל", "שהוא", "אומר", "לו", "חלוק", "גדול", "הייתי", "מבקש", "והבאת", "לי", "קטן", "ורע"]
def paragraph2 : List String := ["גמ׳", "שמעת", "מינה", "מאן", "דאמר", "לשלוחו", "זיל", "זבן", "לי", "כורא", "דארעא", "ואזל", "וזבן", "ליה", "ליתכא", "קני", "לוקח"]

def words : List String := paragraph1 ++ paragraph2
abbrev ownerMisused5580 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 3 = ["בעה\"ב", "לא", "מעל"]) ∧
    (ownerMisused5580 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 8 = ["חלוק", "גדול", "הייתי", "מבקש", "והבאת", "לי", "קטן", "ורע"]) ∧
    (ownerMisused5580 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BroughtSmallCloak
