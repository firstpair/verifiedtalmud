import VerifiedTalmud.Catalog
/-! 41a:13–15. The verse doubles the word for boiling, so either order counts. The flags record a half-roasted and a boiled lamb. A lamb roasted beyond need is neither. -/
namespace Talmud.FullyRoastedPaschalLamb
open Catalog

def paragraph13 : List String := ["עולא", "אמר", "אפילו", "תימא", "ר\"מ", "שאני", "הכא", "דאמר", "קרא", "ובשל", "מבושל", "מ\"מ"]
def paragraph14 : List String := ["ת\"ר", "יכול", "צלאו", "כל", "צורכו", "יהא", "חייב", "ת\"ל", "(שמות", "יב,", "ט)", "אל", "תאכל", "ממנו", "נא", "ובשל", "מבושל", "במים", "נא", "ובשל", "מבושל", "אמרתי", "לך", "ולא", "שצלאו", "כל", "צורכו"]
def paragraph15 : List String := ["היכי", "דמי", "אמר", "רב", "אשי", "דשויא", "חרוכא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev liable (halfRoasted boiled : Bool) := halfRoasted || boiled
abbrev countsAsBoiled (boiledFirst boiledAfterRoasting : Bool) := boiledFirst || boiledAfterRoasting

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 3 = ["עולא", "אמר", "אפילו"]) else
  if p = «rav-ashi» then decide ((words.drop 41).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (f a : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 5).take 6 = ["שאני", "הכא", "דאמר", "קרא", "ובשל", "מבושל"]) ∧
    (countsAsBoiled f a = false ↔ f = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> decide

theorem consequence (h b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 30).take 9 = ["נא", "ובשל", "מבושל", "אמרתי", "לך", "ולא", "שצלאו", "כל", "צורכו"]) ∧
    (liable h b = false ↔ h = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

end Talmud.FullyRoastedPaschalLamb
