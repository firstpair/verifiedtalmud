import VerifiedTalmud.Catalog
/-! 56b:3–4. Ḥizkiya: the meat is not yet consigned to burning. Rabbi Yoḥanan: it is already excluded from eating. Whoever validates the intent exempts the eater, and whoever disqualifies holds him liable. -/
namespace Talmud.NightBeforeTheThirdDay
open Catalog

def paragraph3 : List String := ["איתמר", "המחשב", "לאור", "שלישי", "חזקיה", "אמר", "כשר", "רבי", "יוחנן", "אמר", "פסול", "חזקיה", "אמר", "כשר", "דהא", "לא", "אינתיק", "לשריפה", "רבי", "יוחנן", "אמר", "פסול", "דהא", "אידחי", "ליה", "מאכילה"]
def paragraph4 : List String := ["האוכל", "לאור", "שלישי", "חזקיה", "אמר", "פטור", "דלא", "אינתיק", "לשריפה", "רבי", "יוחנן", "אמר", "חייב", "דהא", "אידחי", "לי'", "מאכילה"]

def words : List String := paragraph3 ++ paragraph4
abbrev valid (yohananView : Bool) := !yohananView
abbrev liable (yohananView : Bool) := yohananView

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 4).take 3 = ["חזקיה", "אמר", "כשר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 4 = ["רבי", "יוחנן", "אמר", "פסול"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 7 = ["חזקיה", "אמר", "כשר", "רבי", "יוחנן", "אמר", "פסול"]) ∧
    (valid y = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 3 = ["חזקיה", "אמר", "פטור"]) ∧
    (liable y ≠ valid y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.NightBeforeTheThirdDay
