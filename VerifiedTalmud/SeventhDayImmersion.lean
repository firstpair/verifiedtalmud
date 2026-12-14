import VerifiedTalmud.Catalog
/-! 67b:8–10. Number the clean days. The proposal is immersion by day on the seventh. The first flag records purity after the act according to Rabbi Shimon’s reading of the verse. The second records the Sages’ prohibition. -/
namespace Talmud.SeventhDayImmersion
open Catalog

def paragraph8 : List String := ["אמר", "ליה", "רב", "פפא", "לרבא", "ולאביי", "מכדי", "האידנא", "כולהו", "ספק", "זבות", "שוינהו", "רבנן", "ליטבלינהו", "ביממא", "דשביעאה"]
def paragraph9 : List String := ["משום", "דרבי", "שמעון", "דתניא", "(ויקרא", "טו,", "כח)", "אחר", "תטהר", "אחר", "אחר", "לכולן", "שלא", "תהא", "טומאה", "מפסקת", "ביניהן", "ר'", "שמעון", "אומר", "אחר", "תטהר", "אחר", "מעשה", "תטהר"]
def paragraph10 : List String := ["אבל", "אמרו", "חכמים", "אסור", "לעשות", "כן", "שמא", "תבא", "לידי", "ספק"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev practice (pureByVerse rabbisForbid : Bool) := pureByVerse && !rabbisForbid

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 1 = ["פפא"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["לרבא"]) else
  if p = «abaye» then decide ((words.drop 5).take 1 = ["ולאביי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 34).take 2 = ["שמעון", "אומר"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 3 = ["ליטבלינהו", "ביממא", "דשביעאה"]) ∧
    (d = 7 → d + 1 = 8 ∧ d < 8) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 38).take 3 = ["אחר", "מעשה", "תטהר"] ∧
     (words.drop 44).take 7 = ["אסור", "לעשות", "כן", "שמא", "תבא", "לידי", "ספק"]) ∧
    (practice true f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SeventhDayImmersion
