import VerifiedTalmud.Catalog
/-! 12a:6–7. The flags mark intents of place and time mixed together, and an intent of time alone. Mixed intents disqualify without karet. The flags mark intent of time stated first and Rabbi Yehuda’s view. Time first makes it piggul; the Sages hold either order disqualifies without karet. -/
namespace Talmud.IntentOfTimeBeforePlace
open Catalog

def paragraph6 : List String := ["לאכול", "כזית", "בחוץ", "כזית", "למחר", "כזית", "למחר", "כזית", "בחוץ", "כחצי", "זית", "בחוץ", "כחצי", "זית", "למחר", "כחצי", "זית", "למחר", "כחצי", "זית", "בחוץ", "פסול", "ואין", "בו", "כרת"]
def paragraph7 : List String := ["א\"ר", "יהודה", "זה", "הכלל", "אם", "מחשבת", "הזמן", "קדמה", "למחשבת", "המקום", "פיגול", "וחייבין", "עליו", "כרת", "אם", "מחשבת", "המקום", "קדמה", "למחשבת", "הזמן", "פסול", "ואין", "בו", "כרת", "וחכמי'", "אומרים", "זה", "וזה", "פסול", "ואין", "בו", "כרת:"]

def words : List String := paragraph6 ++ paragraph7
abbrev karetFirstTanna (mixed timeOnly : Bool) := !mixed && timeOnly
abbrev piggul (timeFirst yehudaView : Bool) := timeFirst && yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 2 = ["יהודה", "זה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 4 = ["כזית", "בחוץ", "כזית", "למחר"]) ∧
    (karetFirstTanna true t = false ∧ karetFirstTanna false true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (y t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 7 = ["אם", "מחשבת", "הזמן", "קדמה", "למחשבת", "המקום", "פיגול"]) ∧
    (piggul true true = true ∧ piggul false y = false ∧ piggul t false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases t <;> decide

end Talmud.IntentOfTimeBeforePlace
