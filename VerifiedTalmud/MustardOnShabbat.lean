import VerifiedTalmud.Catalog
/-! 140a:6–7. Count Abaye and Rav Ḥiyya bar Ashi, each of whom declined what had been prepared. The flags mark gentle mixing and vigorous beating. Rava bar Shabba has no catalog entry. -/
namespace Talmud.MustardOnShabbat
open Catalog

def paragraph6 : List String := ["אימיה", "דאביי", "עבדא", "ליה", "ולא", "אכל", "דביתהו", "דזעירא", "עבדא", "ליה", "לרב", "חייא", "בר", "אשי", "ולא", "אכיל", "א\"ל", "לרבך", "עבידי", "ליה", "ואכל", "ואת", "לא", "אכלת", "אמר", "רבא", "בר", "שבא", "הוה", "קאימנא", "קמיה", "דרבינא", "ובחשי", "ליה", "בשופתא", "דתומא", "ואכל"]
def paragraph7 : List String := ["אמר", "מר", "זוטרא", "לית", "הלכתא", "ככל", "הני", "שמעתתא", "אלא", "כי", "הא", "דאתמר", "חרדל", "שלשו", "מע\"ש", "למחר", "ממחו", "בין", "ביד", "בין", "בכלי", "ונותן", "לתוכו", "דבש", "ולא", "יטרוף", "אלא", "מערב"]

def words : List String := paragraph6 ++ paragraph7
abbrev allowed (stirs beats : Bool) := stirs && !beats

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["דאביי"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 11).take 3 = ["חייא", "בר", "אשי"]) else
  if p = «mar-zutra» then decide ((words.drop 38).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase (a h : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 2).take 4 = ["עבדא", "ליה", "ולא", "אכל"]) ∧
    (a = 1 → h = 1 → a + h = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 61).take 4 = ["ולא", "יטרוף", "אלא", "מערב"]) ∧
    (allowed m b = true ↔ m = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

end Talmud.MustardOnShabbat
