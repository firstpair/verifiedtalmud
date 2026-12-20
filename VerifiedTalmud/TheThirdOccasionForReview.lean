import VerifiedTalmud.Catalog
/-! 16b:5. Treat Rabbi Yitzḥak’s list as three sufficient grounds within the saying. Rabbi Avin comments on the third. Isolate its contribution without assuming the occasions mutually exclusive. Track Sarai and Abram as Sarah and Abraham across the two quotations. On a strict event timeline, surviving to mourn places the complainant’s death first. The inference models the order used in the teaching, without inferring causation. -/
namespace Talmud.TheThirdOccasionForReview
open Catalog

def words : List String := ["וא\"ר", "יצחק", "ג'", "דברים", "מזכירין", "עונותיו", "של", "אדם", "אלו", "הן", "קיר", "נטוי", "ועיון", "תפלה", "ומוסר", "דין", "על", "חבירו", "דא\"ר", "(אבין)", "כל", "המוסר", "דין", "על", "חבירו", "הוא", "נענש", "תחלה", "שנאמר", "(בראשית", "טז,", "ה)", "ותאמר", "שרי", "אל", "אברם", "חמסי", "עליך", "וכתיב", "(בראשית", "כג,", "ב)", "ויבא", "אברהם", "לספוד", "לשרה", "ולבכותה"]


def recalled (wall reliance appeal : Bool) := wall || reliance || appeal
def survivesToMourn (deathOfMourner deathOfOther : Nat) :=
  decide (deathOfOther < deathOfMourner)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 1 = ["יצחק"]) else
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 19).take 1 = ["(אבין)"]) else
  if p = «sarah» then decide ((words.drop 33).take 1 = ["שרי"]) else
  if p = «abraham» then decide ((words.drop 35).take 1 = ["אברם"]) else
  false

theorem addedCase (w r a : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 10).take 8 = ["קיר", "נטוי", "ועיון", "תפלה", "ומוסר", "דין", "על", "חבירו"]) ∧
    (recalled w r a ≠ recalled w r false ↔ w = false ∧ r = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> cases a <;> decide

theorem twoNames (s mourning a : Nat) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «sarah» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 32).take 6 = ["ותאמר", "שרי", "אל", "אברם", "חמסי", "עליך"] ∧
     (words.drop 42).take 5 = ["ויבא", "אברהם", "לספוד", "לשרה", "ולבכותה"]) ∧
    (s < mourning → mourning < a → survivesToMourn a s = true ∧ survivesToMourn s a = false) := by
  refine ⟨by decide, ?_⟩
  simp [survivesToMourn] <;> omega

end Talmud.TheThirdOccasionForReview
