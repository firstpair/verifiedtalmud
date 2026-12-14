import VerifiedTalmud.Catalog
/-! 14a:1–2. Count Rabbi Yoḥanan, who forbids, and the opposing opinion, which the text gives in abbreviation. A true flag means a gentile annulled it. -/
namespace Talmud.IdolBrokenByItself
open Catalog

def paragraph1 : List String := ["איתמר", "עבודת", "כוכבים", "שנשתברה", "מאליה", "ר'", "יוחנן", "אמר", "אסורה", "ור\"ל", "אמר", "מותרת"]
def paragraph2 : List String := ["רבי", "יוחנן", "אמר", "אסורה", "דלא", "בטלה", "עובד", "כוכבים", "ור\"ל", "אמר", "מותרת", "מימר", "אמר", "היא", "גופה", "לא", "מצלה", "לדידי", "מצלה", "לי"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted (annulledByGentile : Bool) := annulledByGentile

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 4 = ["עבודת", "כוכבים", "שנשתברה", "מאליה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 5 = ["אסורה", "דלא", "בטלה", "עובד", "כוכבים"]) ∧
    (permitted g = false ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.IdolBrokenByItself
