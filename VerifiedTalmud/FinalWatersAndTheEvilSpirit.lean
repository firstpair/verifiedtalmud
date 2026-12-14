import VerifiedTalmud.Catalog
/-! 105b:4–5. The first flag marks having handled salt at the meal and the second that it may contain Sodomite salt, which blinds. The flags mark messiness, Abaye’s first reason, and the evil spirit, the reason his master gave. The master, Rabba, is not named in the paragraph and is not linked. -/
namespace Talmud.FinalWatersAndTheEvilSpirit
open Catalog

def paragraph4 : List String := ["אמר", "רב", "יהודה", "בריה", "דרבי", "חייא", "מפני", "מה", "אמרו", "מים", "אחרונים", "חובה", "שמלח", "סדומית", "יש", "שמסמא", "את", "העינים", "אמר", "אביי", "ומשתכח", "כי", "קורטא", "בכורא", "אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "כל", "מלחא", "מאי", "אמר", "ליה", "לא", "מבעיא"]
def paragraph5 : List String := ["אמר", "אביי", "מריש", "הוה", "אמינא", "האי", "דלא", "משו", "מיא", "בתראי", "על", "ארעא", "משום", "זוהמא", "אמר", "לי", "מר", "משום", "דשריא", "רוח", "רעה", "עלייהו"]

def words : List String := paragraph4 ++ paragraph5
abbrev mustWash (handledSalt mayBeSodomite : Bool) := handledSalt && mayBeSodomite
abbrev avoidGround (mess evilSpirit : Bool) := mess || evilSpirit

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-hiyya» then decide ((words.drop 1).take 5 = ["רב", "יהודה", "בריה", "דרבי", "חייא"]) else
  if p = «abaye» then decide ((words.drop 18).take 3 = ["אמר", "אביי", "ומשתכח"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 26).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 30).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (a s : Bool) :
    (inPassage «yehudah-b-hiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 12 = ["מפני", "מה", "אמרו", "מים", "אחרונים", "חובה", "שמלח", "סדומית", "יש", "שמסמא", "את", "העינים"]) ∧
    (mustWash a true = a ∧ mustWash false s = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (m e : Bool) :
    (inPassage «yehudah-b-hiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 41).take 20 = ["מריש", "הוה", "אמינא", "האי", "דלא", "משו", "מיא", "בתראי", "על", "ארעא", "משום", "זוהמא", "אמר", "לי", "מר", "משום", "דשריא", "רוח", "רעה", "עלייהו"]) ∧
    (avoidGround m true = true ∧ (avoidGround m e = false ↔ (m = false ∧ e = false))) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

end Talmud.FinalWatersAndTheEvilSpirit
