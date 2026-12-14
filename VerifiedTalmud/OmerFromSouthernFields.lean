import VerifiedTalmud.Catalog
/-! 85b:4–5. The first flag marks a southern field. The second says the sun both rises and sets on it. The field is about three seah, counted here as six half-seah. Half is ploughed and half is sown. -/
namespace Talmud.OmerFromSouthernFields
open Catalog

def paragraph4 : List String := ["אמר", "רבי", "יוחנן", "אין", "מביאין", "את", "העומר", "אלא", "מן", "השדות", "המודרמות", "שבארץ", "ישראל", "שבהן", "חמה", "זורחת", "ומהן", "חמה", "שוקעת"]
def paragraph5 : List String := ["תניא", "נמי", "הכי", "אבא", "שאול", "אומר", "עומר", "היה", "בא", "מבקעת", "בית", "מקלה", "כבת", "ג'", "סאין", "היתה", "ושדה", "מודרמת", "היתה", "ובה", "חמה", "זורחת", "וממנה", "חמה", "שוקעת", "ניר", "חציה", "וזורע", "חציה", "ניר", "חציה", "וזורע", "חציה"]

def words : List String := paragraph4 ++ paragraph5
abbrev fitForOmer (southern sunRisesAndSets : Bool) := southern && sunRisesAndSets

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «abba-shaul» then decide ((words.drop 22).take 3 = ["אבא", "שאול", "אומר"]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 7).take 6 = ["אלא", "מן", "השדות", "המודרמות", "שבארץ", "ישראל"]) ∧
    (fitForOmer s r = true ↔ (s = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (f p s : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 44).take 4 = ["ניר", "חציה", "וזורע", "חציה"]) ∧
    (f = 6 → p + s = f → p = s → p = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OmerFromSouthernFields
