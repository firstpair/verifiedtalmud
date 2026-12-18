import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 76a:3–4. The flags mark warm barley bread applied and an emission that follows. Rava son of Rabba asked; Rav Yosef answered that the emission is then examined. The flags mark a man like Jacob and one who never had an emission. Jacob called Reuben “the first of my strength”, so he never had one; not everyone is like him. -/
namespace Talmud.BarleyBreadAndJacobsStrength
open Catalog

def paragraph3 : List String := ["שלח", "ליה", "רבא", "בריה", "דרבה", "לרב", "יוסף", "ילמדנו", "רבינו", "היכי", "עבדינן", "א\"ל", "מייתינן", "נהמא", "חמימא", "דשערי", "ומנחינן", "ליה", "אבי", "פוקרי", "ומקרי", "וחזינן", "ליה"]
def paragraph4 : List String := ["אמר", "אביי", "אטו", "כ\"ע", "יעקב", "אבינו", "הואי", "דכתיב", "ביה", "(בראשית", "מט,", "ג)", "כחי", "וראשית", "אוני", "שלא", "ראה", "קרי", "מימיו"]

def words : List String := paragraph3 ++ paragraph4
abbrev verified (warmBread emitted : Bool) := warmBread && emitted
abbrev firstFruits (likeJacob neverEmitted : Bool) := likeJacob && neverEmitted

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 5).take 2 = ["לרב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 23).take 2 = ["אמר", "אביי"]) else
  if p = «jacob» then decide ((words.drop 27).take 2 = ["יעקב", "אבינו"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rava-son-of-rabbah» then decide ((paragraph3.drop 2).take 3 = ["רבא", "בריה", "דרבה"]) else
  false

theorem textualCase (e : Bool) :
    (participant «rava-son-of-rabbah» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 12).take 4 = ["מייתינן", "נהמא", "חמימא", "דשערי"]) ∧
    (verified true true = true ∧ verified false e = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n : Bool) :
    (participant «rava-son-of-rabbah» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 38).take 4 = ["שלא", "ראה", "קרי", "מימיו"]) ∧
    (firstFruits true true = true ∧ firstFruits false n = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.BarleyBreadAndJacobsStrength
