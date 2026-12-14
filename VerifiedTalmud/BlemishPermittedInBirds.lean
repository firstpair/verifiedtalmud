import VerifiedTalmud.Catalog
/-! 25a:9–10. A true flag marks a bird offering. A true flag means a verse excludes acceptance. The questioner, Rav Sima son of Rav Idi or of Rav Ashi, has no catalog entry. -/
namespace Talmud.BlemishPermittedInBirds
open Catalog

def paragraph9 : List String := ["אמר", "ליה", "רב", "סימא", "בריה", "דרב", "אידי", "לרב", "אשי", "ואמרי", "לה", "רב", "סימא", "בריה", "דרב", "אשי", "לרב", "אשי", "ואימא", "עון", "בעל", "מום", "שהותר", "מכללו", "בעופות", "דאמר", "מר", "תמות", "וזכרות", "בבהמה", "ואין", "תמות", "וזכרות", "בעופות"]
def paragraph10 : List String := ["אמר", "ליה", "עליך", "אמר", "קרא", "לא", "ירצה", "(ויקרא", "כב,", "כ)", "כי", "לא", "לרצון", "יהיה", "לכם:"]

def words : List String := paragraph9 ++ paragraph10
abbrev blemishDisqualifies (bird : Bool) := !bird
abbrev frontplateAtones (verseExcludes : Bool) := !verseExcludes

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 7).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 27).take 7 = ["תמות", "וזכרות", "בבהמה", "ואין", "תמות", "וזכרות", "בעופות"]) ∧
    (blemishDisqualifies b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 44).take 5 = ["כי", "לא", "לרצון", "יהיה", "לכם:"]) ∧
    (frontplateAtones v = false ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BlemishPermittedInBirds
