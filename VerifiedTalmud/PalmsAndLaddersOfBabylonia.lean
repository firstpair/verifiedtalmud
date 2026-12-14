import VerifiedTalmud.Catalog
/-! 78a:17–19. The first flag selects the report about ladders, the second marks a palm trunk. Only a ladder under the report that speaks of palms lacks the exemption. -/
namespace Talmud.PalmsAndLaddersOfBabylonia
open Catalog

def paragraph17 : List String := ["אמר", "רבה", "אמר", "רבי", "חייא", "דקלים", "שבבבל", "אינן", "צריכין", "קבע", "מאי", "טעמא", "כבידן", "קובעתן"]
def paragraph18 : List String := ["ורב", "יוסף", "אמר", "רבי", "אושעיא", "סולמות", "שבבבל", "אינן", "צריכין", "קבע", "מ\"ט", "כבידן", "קובעתן"]
def paragraph19 : List String := ["מאן", "דאמר", "סולמות", "כל", "שכן", "דקלים", "ומאן", "דאמר", "דקלים", "אבל", "סולמות", "לא"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev exempt (laddersView palm : Bool) := laddersView || palm

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["אמר", "רבה", "אמר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 4).take 1 = ["חייא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 14).take 2 = ["ורב", "יוסף"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 18).take 1 = ["אושעיא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 5).take 5 = ["דקלים", "שבבבל", "אינן", "צריכין", "קבע"] ∧
     (words.drop 19).take 5 = ["סולמות", "שבבבל", "אינן", "צריכין", "קבע"]) ∧
    (exempt v true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v p : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 27).take 12 = ["מאן", "דאמר", "סולמות", "כל", "שכן", "דקלים", "ומאן", "דאמר", "דקלים", "אבל", "סולמות", "לא"]) ∧
    (exempt v p = false ↔ v = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases p <;> decide

end Talmud.PalmsAndLaddersOfBabylonia
