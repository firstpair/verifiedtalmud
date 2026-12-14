import VerifiedTalmud.Catalog
/-! 68b:8–9. The flags mark a daughter who has come of age and one who has married. Ravina and Rav Adda bar Ahava, who report it, are left unnamed because others share those names. One case is a daughter still maintained by the brothers, the other one who is not. -/
namespace Talmud.ProtestOfGrownAndMarriedOrphan
open Catalog

def paragraph8 : List String := ["אמר", "ליה", "רבינא", "לרבא", "אמר", "לן", "רב", "אדא", "בר", "אהבה", "משמך", "בגרה", "אינה", "צריכה", "למחות", "נישאת", "אינה", "צריכה", "למחות", "בגרה", "ונישאת", "צריכה", "למחות"]
def paragraph9 : List String := ["מי", "אמר", "רבא", "הכי", "והא", "איתיביה", "רבא", "לרב", "נחמן", "יתומה", "ושני", "ליה", "הא", "דמחי", "הא", "דלא", "מחי", "לא", "קשיא", "הא", "דקא", "מיתזנא", "מינייהו", "הא", "דלא", "קא", "מיתזנא", "מינייהו"]

def words : List String := paragraph8 ++ paragraph9
abbrev mustProtest (grown married : Bool) := grown && married

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 30).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase (g m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 11).take 12 = ["בגרה", "אינה", "צריכה", "למחות", "נישאת", "אינה", "צריכה", "למחות", "בגרה", "ונישאת", "צריכה", "למחות"]) ∧
    (mustProtest g m = true ↔ g = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases m <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 42).take 9 = ["הא", "דקא", "מיתזנא", "מינייהו", "הא", "דלא", "קא", "מיתזנא", "מינייהו"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ProtestOfGrownAndMarriedOrphan
