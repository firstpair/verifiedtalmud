import VerifiedTalmud.Catalog
/-! 131b:12–14. The flag says whether the gift is sanctified. The first tithe is included after Ezra’s fine. The flag says whether he slaughters for a priest or gentile. -/
namespace Talmud.GiftsAfterEzrasFine
open Catalog

def paragraph12 : List String := ["ת\"ש", "זה", "הכלל", "כל", "דבר", "שהוא", "בקדושה", "כגון", "תרומה", "ותרומת", "מעשר", "וחלה", "מוציאין", "אותן", "מידם", "וכל", "דבר", "שאינו", "בקדושה", "כגון", "הזרוע", "והלחיים", "והקבה", "אין", "מוציאין", "אותו", "מידם"]
def paragraph13 : List String := ["כגון", "זרוע", "ולא", "זרוע", "ומאי", "ניהו", "מעשר", "ראשון", "ולבתר", "דקנסינהו", "עזרא"]
def paragraph14 : List String := ["ת\"ש", "השוחט", "לכהן", "ולעובד", "כוכבים", "פטור", "מן", "המתנות", "הא", "ללוי", "ולישראל", "חייב", "לא", "תימא", "הא", "ללוי", "ולישראל", "חייב", "אלא", "אימא", "הא", "לישראל", "חייב"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev taken2257 (sanctified : Bool) := sanctified
abbrev exempt2257 (priestOrGentile : Bool) := priestOrGentile

def inPassage (p : Person) : Bool :=
  if p = «ezra» then decide ((words.drop 37).take 1 = ["עזרא"]) else
  false

theorem textualCase  :
    (inPassage «ezra» = true ∧
     (words.drop 3).take 12 = ["כל", "דבר", "שהוא", "בקדושה", "כגון", "תרומה", "ותרומת", "מעשר", "וחלה", "מוציאין", "אותן", "מידם"]) ∧
    (taken2257 true = true ∧ taken2257 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ezra» = true ∧
     (words.drop 39).take 7 = ["השוחט", "לכהן", "ולעובד", "כוכבים", "פטור", "מן", "המתנות"]) ∧
    (exempt2257 true = true ∧ exempt2257 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiftsAfterEzrasFine
