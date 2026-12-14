import VerifiedTalmud.Catalog
/-! 42a:5–6. Another daily offering is also required. The chain runs through five names; Rav Huna and Rav are the last two. The lamb came from a chamber of unexamined animals. -/
namespace Talmud.UnexaminedDailyOffering
open Catalog

def paragraph5 : List String := ["מיתיבי", "רבי", "יוסי", "אומר", "השוחט", "את", "התמיד", "שאינו", "מבוקר", "כהלכתו", "בשבת", "חייב", "חטאת", "וצריך", "תמיד", "אחר"]
def paragraph6 : List String := ["אמר", "ליה", "בר", "מינה", "דההיא", "דהא", "אתמר", "עלה", "אמר", "רב", "שמואל", "בר", "חתאי", "אמר", "רב", "המנונא", "סבא", "אמר", "רב", "יצחק", "בר", "אשיאן", "אמר", "רב", "הונא", "אמר", "רב", "כגון", "שהביאו", "מלשכה", "שאינן", "מבוקרין:"]

def words : List String := paragraph5 ++ paragraph6
abbrev sinOffering (onShabbat unexamined : Bool) := onShabbat && unexamined
def tradent (first : Bool) : Person := if first then «rav-huna» else «rav»
abbrev exempt (occupiedWithMitzva tookFromUnexamined : Bool) := occupiedWithMitzva && !tookFromUnexamined

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 3 = ["רבי", "יוסי", "אומר"]) else
  if p = «rav-huna» then decide ((words.drop 39).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 41).take 3 = ["אמר", "רב", "כגון"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 9 = ["השוחט", "את", "התמיד", "שאינו", "מבוקר", "כהלכתו", "בשבת", "חייב", "חטאת"]) ∧
    (sinOffering true u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 43).take 4 = ["כגון", "שהביאו", "מלשכה", "שאינן"]) ∧
    (tradent true = «rav-huna» ∧ tradent false = «rav» ∧ exempt true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnexaminedDailyOffering
