import VerifiedTalmud.Catalog
/-! 30a:2. Number the moments of the two intentions in order. Test only Rabbi Yehuda’s stated condition of strict priority, with time first. Translate both indices by the same number of moments, without interpreting a tie as priority. -/
namespace Talmud.TimeIntentionPriority
open Catalog

def words : List String := ["תנן", "אמר", "רבי", "יהודה", "זה", "הכלל", "אם", "מחשבת", "הזמן", "קדמה", "למחשבת", "המקום", "פיגול", "וחייבין", "עליו", "כרת", "בשלמא", "לרבי", "יוחנן", "היינו", "דקתני", "זה", "הכלל", "אלא", "לאילפא", "מאי", "זה", "הכלל", "קשיא:"]

def prior (t p : Nat) := t < p

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 1 = ["יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 1 = ["יוחנן"]) else
  if p = «ilfa» then decide ((words.drop 24).take 1 = ["לאילפא"]) else
  false

theorem textualCase (t p d : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ilfa» = true ∧
     (words.drop 6).take 6 = ["אם", "מחשבת", "הזמן", "קדמה", "למחשבת", "המקום"]) ∧
    (t < p → (prior (t+d) p ↔ d < p-t)) := by
  refine ⟨by decide, ?_⟩
  unfold prior
  omega

theorem consequence (t p d : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ilfa» = true ∧
     (words.drop 4).take 6 = ["זה", "הכלל", "אם", "מחשבת", "הזמן", "קדמה"]) ∧
    (prior (t+d) (p+d) ↔ prior t p) := by
  refine ⟨by decide, ?_⟩
  unfold prior
  omega

end Talmud.TimeIntentionPriority
