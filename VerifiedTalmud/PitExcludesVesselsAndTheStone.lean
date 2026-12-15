import VerifiedTalmud.Catalog
/-! 28b:5–8. The flags mark that an animal fell and that vessels broke. The digger of a pit pays for the animal and not for the vessels. רב אושעיא is identified with rav-hoshaya, the Babylonian Amora (catalog alias). The flag marks the first clause. Comparing a stone left in the public domain to a pit is difficult for Rav; the liability for the flask broken on the stone is difficult for Shmuel. -/
namespace Talmud.PitExcludesVesselsAndTheStone
open Catalog

def paragraph5 : List String := ["מתיב", "רב", "אושעיא", "(שמות", "כא,", "לג)", "ונפל", "שמה", "שור", "או", "חמור", "שור", "ולא", "אדם", "חמור", "ולא", "כלים", "מכאן", "אמרו", "נפל", "לתוכו", "שור", "וכליו", "ונשתברו", "חמור", "וכליו", "ונתקרעו", "חייב", "על", "הבהמה", "ופטור", "על", "הכלים", "הא", "למה", "זה", "דומה", "לאבנו", "וסכינו", "ומשאו", "שהניחן", "ברה\"ר", "והזיקו"]
def paragraph6 : List String := ["אדרבה", "מה", "דומה", "לזה", "מבעי", "ליה", "אלא", "מאי", "דומה", "לזה", "אבנו", "וסכינו", "ומשאו", "שהניחן", "ברה\"ר", "והזיקו"]
def paragraph7 : List String := ["לפיכך", "אם", "הטיח", "צלוחיתו", "באבן", "חייב"]
def paragraph8 : List String := ["רישא", "קשיא", "לרב", "וסיפא", "קשיא", "לשמואל"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev pitObjection (p : Person) (animal vessel : Bool) : Bool := decide (p = «rav-hoshaya») && animal && !vessel
abbrev troubledBy (firstClause : Bool) : Person := if firstClause then «rav» else «shmuel-(amora)»

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 1).take 2 = ["רב", "אושעיא"]) else
  if p = «rav» then decide ((words.drop 67).take 1 = ["לרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 70).take 1 = ["לשמואל"]) else
  false

theorem textualCase (a v : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 6 = ["שור", "ולא", "אדם", "חמור", "ולא", "כלים"]) ∧
    (pitObjection «rav-hoshaya» a v = true ↔ a = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases v <;> decide

theorem consequence  :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 65).take 6 = ["רישא", "קשיא", "לרב", "וסיפא", "קשיא", "לשמואל"]) ∧
    (troubledBy true = «rav» ∧ troubledBy false = «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PitExcludesVesselsAndTheStone
