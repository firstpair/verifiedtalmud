import VerifiedTalmud.Catalog
/-! 93a:2–3. Abaye points to movement during life in reconciling two reports from Shmuel. Model stable covering by present covering without exposure during movement. A single observation gives a different classification exactly for a covered area exposed in motion. Allow both possibilities during movement. No rule using only the present observation identifies stable covering in every case. -/
namespace Talmud.AbayeAndTheCoveringDuringLife
open Catalog

def paragraph2 : List String := ["גופא", "אמר", "רבי", "אבא", "אמר", "רב", "יהודה", "אמר", "שמואל", "חלב", "שהבשר", "חופה", "אותו", "מותר", "איני", "והאמר", "רבי", "אבא", "אמר", "רב", "יהודה", "אמר", "שמואל", "האי", "תרבא", "דתותי", "מתני", "אסיר"]
def paragraph3 : List String := ["אמר", "אביי", "בהמה", "בחייה", "פרוקי", "מיפרקא", "אמר", "ר'", "יוחנן", "אנא", "לאו", "טבחא", "אנא", "ולאו", "בר", "טבחא", "אנא", "ונהירנא", "דהכי", "הוו", "אמרי", "בי", "מדרשא", "בהמה", "בחייה", "פרוקי", "מיפרקא"]

def words : List String := paragraph2 ++ paragraph3
def covered (now exposed : Bool) := now && !exposed

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["שמואל"]) else
  if p = «abaye» then decide ((words.drop 29).take 1 = ["אביי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 36).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 5 = ["חלב", "שהבשר", "חופה", "אותו", "מותר"] ∧
     (words.drop 23).take 5 = ["האי", "תרבא", "דתותי", "מתני", "אסיר"] ∧
     (words.drop 28).take 6 = ["אמר", "אביי", "בהמה", "בחייה", "פרוקי", "מיפרקא"]) ∧
    (covered c e ≠ c ↔ c = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"] ∧
     (words.drop 30).take 4 = ["בהמה", "בחייה", "פרוקי", "מיפרקא"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ c e, f c = covered c e) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have k := (h true true).symm.trans (h true false); contradiction

end Talmud.AbayeAndTheCoveringDuringLife
