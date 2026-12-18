import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 18b:8–9. A true flag places the women ahead of the man. Rav Ashi cites the verse against Manoah on Rav Naḥman’s view of him. Rank the four positions in the stated order of preference, lower being preferable. Transitivity of the preference is assumed. -/
namespace Talmud.BehindTheManOrder
open Catalog

def paragraph8 : List String := ["אמר", "רב", "אשי", "ולמאי", "דאמר", "רב", "נחמן", "מנוח", "עם", "הארץ", "היה", "אפילו", "בי", "רב", "נמי", "לא", "קרא", "דכתיב", "(בראשית", "כד,", "סא)", "ותקם", "רבקה", "ונערותיה", "ותרכבנה", "על", "הגמלים", "ותלכנה", "אחרי", "האיש", "ולא", "לפני", "האיש"]
def paragraph9 : List String := ["אמר", "רבי", "יוחנן", "אחרי", "ארי", "ולא", "אחרי", "אשה", "אחרי", "אשה", "ולא", "אחרי", "עבודת", "כוכבים", "אחורי", "עבודת", "כוכבים", "ולא", "אחורי", "בית", "הכנסת", "בשעה", "שמתפללין"]

def words : List String := paragraph8 ++ paragraph9
abbrev womenBehind (ahead : Bool) := !ahead

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 1 = ["אשי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 1 = ["נחמן"]) else
  if p = «manoah» then decide ((words.drop 7).take 1 = ["מנוח"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 1 = ["יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rebecca» then decide ((paragraph8.drop 22).take 1 = ["רבקה"]) else
  false

theorem textualCase (b : Bool) :
    (participant «rebecca» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «manoah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 6 = ["ותלכנה", "אחרי", "האיש", "ולא", "לפני", "האיש"]) ∧
    (womenBehind b = true ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b c d : Nat) :
    (participant «rebecca» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «manoah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 5 = ["אחרי", "ארי", "ולא", "אחרי", "אשה"] ∧
     (words.drop 47).take 9 = ["אחורי", "עבודת", "כוכבים", "ולא", "אחורי", "בית", "הכנסת", "בשעה", "שמתפללין"]) ∧
    (a < b → b < c → c < d → a < d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BehindTheManOrder
