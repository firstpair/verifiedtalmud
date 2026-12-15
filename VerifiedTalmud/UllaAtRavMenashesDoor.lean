import VerifiedTalmud.Catalog
/-! 104a:14. The flags mark that he knocked to produce a sound and that it was Shabbat. Ulla treats producing a sound on Shabbat as desecration. Same flags. At Rav Menashe’s house Ulla condemned the knock only as a Shabbat desecration. -/
namespace Talmud.UllaAtRavMenashesDoor
open Catalog

def words : List String := ["ממלאין", "מבור", "הגולה:", "עולא", "איקלע", "לבי", "רב", "מנשה", "אתא", "ההוא", "גברא", "טרף", "אבבא", "אמר", "מאן", "האי", "ליתחל", "גופיה", "דקא", "מחיל", "ליה", "לשבתא"]

abbrev desecrates (knockedForSound shabbat : Bool) : Bool := knockedForSound && shabbat

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 3).take 1 = ["עולא"]) else
  if p = «rav-menashe» then decide ((words.drop 7).take 1 = ["מנשה"]) else
  false

theorem textualCase (k s : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-menashe» = true ∧
     (words.drop 16).take 6 = ["ליתחל", "גופיה", "דקא", "מחיל", "ליה", "לשבתא"]) ∧
    (desecrates k s = true → s = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

theorem consequence (k s : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-menashe» = true ∧
     (words.drop 3).take 5 = ["עולא", "איקלע", "לבי", "רב", "מנשה"]) ∧
    (desecrates k s = true ↔ k = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

end Talmud.UllaAtRavMenashesDoor
