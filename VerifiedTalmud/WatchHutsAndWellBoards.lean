import VerifiedTalmud.Catalog
/-! 21a:7–10. The first flag marks watch huts as against well boards, the second Babylonia as against other lands outside the Land of Israel. The second version allows neither device in either region. -/
namespace Talmud.WatchHutsAndWellBoards
open Catalog

def paragraph7 : List String := ["אמר", "רב", "ירמיה", "בר", "אבא", "אמר", "רב", "אין", "בורגנין", "בבבל", "ולא", "פסי", "ביראות", "בחו\"ל"]
def paragraph8 : List String := ["בורגנין", "בבבל", "לא", "דשכיחי", "בידקי", "פסי", "ביראות", "בחו\"ל", "לא", "דלא", "שכיחי", "מתיבתא", "אבל", "איפכא", "עבדינן"]
def paragraph9 : List String := ["א\"ד", "אמר", "רב", "ירמיה", "בר", "אבא", "אמר", "רב", "אין", "בורגנין", "ופסי", "ביראות", "לא", "בבבל", "ולא", "בחו\"ל", "בורגנין", "בבבל", "לא", "דשכיחי", "בידקי", "בחו\"ל", "נמי", "לא", "דשכיחי", "גנבי"]
def paragraph10 : List String := ["פסי", "ביראות", "בבבל", "לא", "דשכיחי", "מיא", "בחוץ", "לארץ", "נמי", "לא", "דלא", "שכיחי", "מתיבתא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev firstVersion (hut babylonia : Bool) := hut != babylonia
abbrev secondVersion (_hut _babylonia : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 2).take 3 = ["ירמיה", "בר", "אבא"]) else
  if p = «rav» then decide ((words.drop 5).take 3 = ["אמר", "רב", "אין"]) else
  false

theorem textualCase (h b : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 6 = ["אין", "בורגנין", "בבבל", "ולא", "פסי", "ביראות"]) ∧
    (firstVersion h b = true ↔ h ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

theorem consequence (h b : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 41).take 3 = ["לא", "בבבל", "ולא"]) ∧
    (firstVersion h b ≠ secondVersion h b ↔ h ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

end Talmud.WatchHutsAndWellBoards
