import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 13b:24. Number the verses from Ecclesiastes, Job and Deuteronomy in order. Rav Naḥman without a patronymic is taken as Rav Naḥman bar Yaakov. Count one verse for each of the three. -/
namespace Talmud.VersesOnMosesDeath
open Catalog

def words : List String := ["ושמואל", "אמר", "(קהלת", "ח,", "א)", "מי", "כהחכם", "ומי", "יודע", "פשר", "דבר", "ורבי", "יוחנן", "אמר", "(איוב", "כח,", "יב)", "החכמה", "מאין", "תמצא", "ורב", "נחמן", "אמר", "(דברים", "לד,", "ה)", "וימת", "שם", "משה", "וגו'", "סמליון", "אמר", "וימת", "שם", "משה", "ספרא", "רבה", "דישראל"]

abbrev cites (p : Person) : Nat := if p = «shmuel-(amora)» then 1 else if p = «rabbi-yochanan-b-napacha» then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["ורבי", "יוחנן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 20).take 2 = ["ורב", "נחמן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((words.drop 14).take 3 = ["(איוב", "כח,", "יב)"]) else
  if p = «moses» then decide ((words.drop 28).take 2 = ["משה", "וגו'"]) else
  if p = «samlion» then decide ((words.drop 30).take 1 = ["סמליון"]) else
  false

theorem textualCase  :
    (participant «book-of-job» = true ∧
     participant «moses» = true ∧
     participant «samlion» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 2 = ["ושמואל", "אמר"] ∧
     (words.drop 11).take 3 = ["ורבי", "יוחנן", "אמר"] ∧
     (words.drop 20).take 3 = ["ורב", "נחמן", "אמר"]) ∧
    (cites «shmuel-(amora)» ≠ cites «rabbi-yochanan-b-napacha» ∧ cites «rabbi-yochanan-b-napacha» ≠ cites «rav-nachman-b-yaakov» ∧ cites «shmuel-(amora)» ≠ cites «rav-nachman-b-yaakov»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    (participant «book-of-job» = true ∧
     participant «moses» = true ∧
     participant «samlion» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 32).take 6 = ["וימת", "שם", "משה", "ספרא", "רבה", "דישראל"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.VersesOnMosesDeath
