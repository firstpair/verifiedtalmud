import VerifiedTalmud.Catalog
/-! 30a:1–3. The first flag selects Rav’s view; Shmuel treats the money as a gift. The penalty falls where the forbidden thing is. The second flag records that the slave is with the buyer. -/
namespace Talmud.MouseOrHole
open Catalog

def paragraph1 : List String := ["ורב", "ענן", "ברייתא", "לא", "שמיעא", "ליה", "ודשמואל", "ממאי", "דאינה", "מכורה", "ומעות", "חוזרין", "דלמא", "אינה", "מכורה", "ומעות", "מתנה", "מידי", "דהוה", "אמקדש", "אחותו", "דאיתמר", "המקדש", "אחותו", "רב", "אמר", "מעות", "חוזרין", "ושמואל", "אמר", "מעות", "מתנה"]
def paragraph2 : List String := ["א\"ל", "אביי", "לרב", "יוסף", "מאי", "חזית", "דקנסינן", "ליה", "ללוקח", "נקנסיה", "למוכר"]
def paragraph3 : List String := ["אמר", "ליה", "לאו", "עכברא", "גנב", "אלא", "חורא", "גנב", "אי", "לאו", "עכברא", "חורא", "מנא", "ליה", "מסתברא", "היכא", "דאיתיה", "לאיסורא", "קנסינן:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev refunded (ravView invalidAct : Bool) := ravView && invalidAct
abbrev penalized (isBuyer buyerHoldsSlave : Bool) := isBuyer == buyerHoldsSlave

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 0).take 3 = ["ורב", "ענן", "ברייתא"]) else
  if p = «rav» then decide ((words.drop 24).take 4 = ["רב", "אמר", "מעות", "חוזרין"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 28).take 4 = ["ושמואל", "אמר", "מעות", "מתנה"]) else
  if p = «abaye» then decide ((words.drop 33).take 3 = ["אביי", "לרב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 34).take 4 = ["לרב", "יוסף", "מאי", "חזית"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 22).take 10 = ["המקדש", "אחותו", "רב", "אמר", "מעות", "חוזרין", "ושמואל", "אמר", "מעות", "מתנה"]) ∧
    (refunded v true = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 57).take 5 = ["מסתברא", "היכא", "דאיתיה", "לאיסורא", "קנסינן:"]) ∧
    (penalized b true = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MouseOrHole
