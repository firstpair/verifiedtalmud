import VerifiedTalmud.Catalog
/-! 44b:2–3. The first flag marks coins on it now, the second Rabbi Shimon’s view without set-aside status, the third coins on it at twilight. Never while coins lie on it; once they are gone, Rabbi Shimon permits it even if they were there at twilight. Rabbi Shimon is the Tanna shimon-bar-yochai. Ulla cites an objection by Rabbi Eliezer, left unnamed because in this Amoraic setting it may be Rabbi Elazar. Rav follows Rabbi Yehuda (rabbi-yehudah-b-ilai), who holds set-aside status; the baraita is Rabbi Shimon’s. -/
namespace Talmud.WagonBaseWithCoinsOnShabbat
open Catalog

def paragraph2 : List String := ["אמר", "עולא", "מתיב", "ר'", "אליעזר", "מוכני", "שלה", "בזמן", "שהיא", "נשמטת", "אין", "חיבור", "לה", "ואין", "נמדדת", "עמה", "ואין", "מצלת", "עמה", "באהל", "המת", "ואין", "גוררין", "אותה", "בשבת", "בזמן", "שיש", "עליה", "מעות"]
def paragraph3 : List String := ["הא", "אין", "עליה", "מעות", "שריא", "אף", "על", "גב", "דהוו", "עליה", "ביה\"ש", "ההיא", "ר'", "שמעון", "היא", "דלית", "ליה", "מוקצה", "ורב", "כרבי", "יהודה", "סבירא", "ליה"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayDrag (coinsNow shimonView coinsAtDusk : Bool) : Bool := !coinsNow && (shimonView || !coinsAtDusk)
abbrev followsTanna (p : Person) : Option Person := if p = «rav» then some «rabbi-yehudah-b-ilai» else none

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 40).take 3 = ["ההיא", "ר'", "שמעון"]) else
  if p = «rav» then decide ((words.drop 47).take 3 = ["ורב", "כרבי", "יהודה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 48).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase (n s d : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 11 = ["הא", "אין", "עליה", "מעות", "שריא", "אף", "על", "גב", "דהוו", "עליה", "ביה\"ש"]) ∧
    (mayDrag n s d = true ↔ (n = false ∧ (s = true ∨ d = false))) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> cases d <;> decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 40).take 7 = ["ההיא", "ר'", "שמעון", "היא", "דלית", "ליה", "מוקצה"]) ∧
    (followsTanna «rav» = some «rabbi-yehudah-b-ilai» ∧ mayDrag false true true = true ∧ mayDrag false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WagonBaseWithCoinsOnShabbat
