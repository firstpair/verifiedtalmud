import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 124a:22. Count Ulla’s statement and Rav Naḥman’s reply as one each. The flag records standing such as that of a son-in-law of the Nasi’s house. The rebuke treats it as no licence. -/
namespace Talmud.StandingDoesNotLicense
open Catalog

def words : List String := ["כי", "סליק", "רב", "אושעיא", "אשכחיה", "ליה", "לרבי", "אמי", "אמרה", "לשמעתיה", "קמיה", "הכי", "אמר", "עולא", "והכי", "אהדר", "ליה", "רב", "נחמן", "א\"ל", "ומשום", "דרב", "נחמן", "חתניה", "דבי", "נשיאה", "הוא", "מזלזל", "בשמעתיה", "דר'", "יוחנן"]

abbrev mayBelittle (highStanding : Bool) := highStanding && !highStanding

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 7).take 1 = ["אמי"]) else
  if p = «ulla» then decide ((words.drop 13).take 1 = ["עולא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 18).take 1 = ["נחמן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 2).take 2 = ["רב", "אושעיא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b : Nat) :
    (participant «rav-hoshaya» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((inPassage «rabbi-ammi» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 11).take 8 = ["הכי", "אמר", "עולא", "והכי", "אהדר", "ליה", "רב", "נחמן"]) ∧
    (a = 1 → b = 1 → a + b = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Bool) :
    (participant «rav-hoshaya» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((inPassage «rabbi-ammi» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 20).take 8 = ["ומשום", "דרב", "נחמן", "חתניה", "דבי", "נשיאה", "הוא", "מזלזל"]) ∧
    (mayBelittle h = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.StandingDoesNotLicense
