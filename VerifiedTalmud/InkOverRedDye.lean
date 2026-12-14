import VerifiedTalmud.Catalog
/-! 19a:8–9. One for writing and one for erasing. Writing over better writing destroys it, and a destructive act is exempt; the second flag marks that. -/
namespace Talmud.InkOverRedDye
open Catalog

def paragraph8 : List String := ["איתמר", "המעביר", "דיו", "על", "גבי", "סיקרא", "בשבת", "רבי", "יוחנן", "וריש", "לקיש", "דאמרי", "תרוייהו", "חייב", "שתים", "אחת", "משום", "כותב", "ואחת", "משום", "מוחק", "דיו", "ע\"ג", "דיו", "סיקרא", "על", "גבי", "סיקרא", "פטור", "סיקרא", "ע\"ג", "דיו", "אמרי", "לה", "חייב", "ואמרי", "לה", "פטור"]
def paragraph9 : List String := ["אמרי", "לה", "חייב", "מוחק", "הוא", "אמרי", "לה", "פטור", "מקלקל", "הוא"]

def words : List String := paragraph8 ++ paragraph9
abbrev liableErasing (erases destructive : Bool) := erases && !destructive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 4 = ["רבי", "יוחנן", "וריש", "לקיש"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 4 = ["רבי", "יוחנן", "וריש", "לקיש"]) else
  false

theorem textualCase (write erase : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 8 = ["חייב", "שתים", "אחת", "משום", "כותב", "ואחת", "משום", "מוחק"]) ∧
    (write = 1 → erase = 1 → write + erase = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 43).take 5 = ["אמרי", "לה", "פטור", "מקלקל", "הוא"]) ∧
    (liableErasing e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.InkOverRedDye
