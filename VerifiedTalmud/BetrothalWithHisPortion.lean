import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 53a:1–2. One who betroths with his priestly portion of offerings, of either sanctity, has not betrothed. Priests may not exchange shares of meal offerings for shares of animal offerings; with no partition there is no ownership to betroth with. -/
namespace Talmud.BetrothalWithHisPortion
open Catalog

def paragraph1 : List String := ["נמנו", "וגמרו", "המקדש", "בחלקו", "בין", "קדשי", "קדשים", "ובין", "קדשים", "קלים", "לא", "קידש", "ורב", "אמר", "עדיין", "היא", "מחלוקת", "אמר", "אביי", "כוותיה", "דר'", "יוחנן", "מסתברא"]
def paragraph2 : List String := ["דתניא", "מנין", "שאין", "חולקים", "מנחות", "כנגד", "זבחים", "ת\"ל", "(ויקרא", "ז,", "ט)", "וכל", "מנחה", "אשר", "תאפה", "בתנור", "(ויקרא", "ז,", "י)", "לכל", "בני", "אהרן", "תהיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev betrothed (usesPortion settledByVote : Bool) := !(usesPortion && settledByVote)
abbrev mayExchange (mealOffering animalOffering : Bool) := !(mealOffering && animalOffering)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 12).take 2 = ["ורב", "אמר"]) else
  if p = «abaye» then decide ((words.drop 18).take 1 = ["אביי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 1 = ["יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «aaron» then decide ((paragraph2.drop 20).take 2 = ["בני", "אהרן"]) else
  false

theorem textualCase (s : Bool) :
    (participant «aaron» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 10 = ["המקדש", "בחלקו", "בין", "קדשי", "קדשים", "ובין", "קדשים", "קלים", "לא", "קידש"]) ∧
    (betrothed true true = false ∧ betrothed false s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (participant «aaron» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 6 = ["מנין", "שאין", "חולקים", "מנחות", "כנגד", "זבחים"]) ∧
    (mayExchange true a = !a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BetrothalWithHisPortion
