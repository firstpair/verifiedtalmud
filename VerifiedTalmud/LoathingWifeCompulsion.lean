import VerifiedTalmud.Catalog
/-! 63b:7–8. A true flag means she says that her husband is repulsive to her. A false flag means she wants him and intends to cause him pain. The flag records that the good outcome came through the help of Heaven. The passage rejects the precedent on that ground. -/
namespace Talmud.LoathingWifeCompulsion
open Catalog

def paragraph7 : List String := ["היכי", "דמיא", "מורדת", "אמר", "אמימר", "דאמרה", "בעינא", "ליה", "ומצערנא", "ליה", "אבל", "אמרה", "מאיס", "עלי", "לא", "כייפינן", "לה", "מר", "זוטרא", "אמר", "כייפינן", "לה"]
def paragraph8 : List String := ["הוה", "עובדא", "ואכפה", "מר", "זוטרא", "ונפק", "מיניה", "רבי", "חנינא", "מסורא", "ולא", "היא", "התם", "סייעתא", "דשמיא", "הוה"]

def words : List String := paragraph7 ++ paragraph8
abbrev amemarCompels (loathes : Bool) := !loathes
abbrev zutraCompels (_loathes : Bool) := true
abbrev precedent (heavenlyHelp : Bool) := !heavenlyHelp

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 4).take 1 = ["אמימר"]) else
  if p = «mar-zutra» then decide ((words.drop 17).take 2 = ["מר", "זוטרא"]) else
  if p = «rav-hanina-from-sura» then decide ((words.drop 30).take 2 = ["חנינא", "מסורא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-hanina-from-sura» = true ∧
     (words.drop 10).take 12 = ["אבל", "אמרה", "מאיס", "עלי", "לא", "כייפינן", "לה", "מר", "זוטרא", "אמר", "כייפינן", "לה"]) ∧
    (amemarCompels l ≠ zutraCompels l ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (h : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-hanina-from-sura» = true ∧
     (words.drop 32).take 6 = ["ולא", "היא", "התם", "סייעתא", "דשמיא", "הוה"]) ∧
    (precedent h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LoathingWifeCompulsion
