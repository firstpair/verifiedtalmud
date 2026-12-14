import VerifiedTalmud.Catalog
/-! 62a:5–7. The first flag marks a view that holds the kindler liable for hidden goods, which is Rabbi Yehuda’s. Shmuel supplies this as the tradition Rav had heard. Here the first flag marks the view that judges indirect damage. Without it the question does not arise, and with it the answer turns only on whether the enactment was made, which is left open. -/
namespace Talmud.RobbedPartyOathForFire
open Catalog

def paragraph5 : List String := ["אמר", "רב", "שמעית", "מילתא", "לר'", "יהודה", "ולא", "ידענא", "מאי", "היא", "אמר", "שמואל", "ולא", "ידע", "אבא", "מאי", "שמיע", "ליה", "לר'", "יהודה", "דמחייב", "על", "נזקי", "טמון", "באש", "עשו", "תקנת", "נגזל", "באשו"]
def paragraph6 : List String := ["בעי", "אמימר", "עשו", "תקנת", "נגזל", "במסור", "או", "לא", "אליבא", "דמ\"ד", "לא", "דיינינן", "דינא", "דגרמי", "לא", "תבעי", "לך", "דמסירות", "נמי", "לא", "דיינינן"]
def paragraph7 : List String := ["אלא", "כי", "תבעי", "לך", "אליבא", "דמ\"ד", "דיינינן", "דינא", "דגרמי", "עשו", "תקנת", "נגזל", "במסור", "דמשתבע", "ושקיל", "או", "לא", "תיקו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev swearsAndCollects (liableInCase enacted : Bool) := liableInCase && enacted

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "שמעית"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 1 = ["שמואל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 2 = ["יהודה", "דמחייב"]) else
  if p = «amemar» then decide ((words.drop 30).take 1 = ["אמימר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 25).take 4 = ["עשו", "תקנת", "נגזל", "באשו"]) ∧
    (swearsAndCollects true true = true ∧ swearsAndCollects false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 59).take 8 = ["עשו", "תקנת", "נגזל", "במסור", "דמשתבע", "ושקיל", "או", "לא"]) ∧
    (swearsAndCollects false e = false ∧ swearsAndCollects true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RobbedPartyOathForFire
