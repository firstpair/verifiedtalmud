import VerifiedTalmud.Catalog
/-! 60a:8–9. The flags say whether each event takes the woman out of a tie. Rava treats both as releasing. Abaye says a bill of divorce removes her from the brother-in-law’s domain while death brings her into it. -/
namespace Talmud.DivorceAndDeathDirections
open Catalog

def paragraph8 : List String := ["אמר", "רבא", "גט", "להוציא", "ומיתה", "להוציא", "מה", "ששייר", "גט", "גמרתו", "מיתה", "אמר", "ליה", "אביי", "מי", "דמי", "גט", "מוציאה", "מרשות", "יבם", "מיתה", "מכנסה", "לרשות", "יבם"]
def paragraph9 : List String := ["אלא", "אמר", "אביי", "התם", "טעמא", "מאי", "גזירה", "משום", "מהיום", "אם", "מתי", "הרי", "זה", "גט"]

def words : List String := paragraph8 ++ paragraph9
abbrev sameDirection (getReleases deathReleases : Bool) := getReleases == deathReleases

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 13).take 1 = ["אביי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 4 = ["גט", "להוציא", "ומיתה", "להוציא"]) ∧
    (sameDirection true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 8 = ["גט", "מוציאה", "מרשות", "יבם", "מיתה", "מכנסה", "לרשות", "יבם"]) ∧
    (sameDirection true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DivorceAndDeathDirections
