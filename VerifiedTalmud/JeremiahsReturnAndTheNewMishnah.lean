import VerifiedTalmud.Catalog
/-! 165b:15–16. The first paragraph ends with the study hall. The Mishnah marker begins the following paragraph and separates the monetary rule from the story. Convert each sela to four dinars and a maneh to one hundred dinars. The lower amount switches from the sela figure to the dinar figure. -/
namespace Talmud.JeremiahsReturnAndTheNewMishnah
open Catalog

def paragraph15 : List String := ["ועל", "דא", "עיילוהו", "לרבי", "ירמיה", "בבי", "מדרשא:"]
def paragraph16 : List String := ["מתני׳", "כתוב", "בו", "זוזין", "מאה", "דאינון", "סלעין", "עשרין", "אין", "לו", "אלא", "עשרין", "זוזין", "מאה", "דאינון", "תלתין", "סלעין", "אין", "לו", "אלא", "מנה"]

def words : List String := paragraph15 ++ paragraph16
abbrev claim (dinars sela : Nat) := min dinars (4*sela)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 3).take 2 = ["לרבי", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 7 = ["ועל", "דא", "עיילוהו", "לרבי", "ירמיה", "בבי", "מדרשא:"]) ∧
    (paragraph15.getLast? = some "מדרשא:" ∧ paragraph16.head? = some "מתני׳") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 10).take 9 = ["זוזין", "מאה", "דאינון", "סלעין", "עשרין", "אין", "לו", "אלא", "עשרין"] ∧
     (words.drop 19).take 9 = ["זוזין", "מאה", "דאינון", "תלתין", "סלעין", "אין", "לו", "אלא", "מנה"]) ∧
    (claim 100 20 = 80 ∧ claim 100 30 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JeremiahsReturnAndTheNewMishnah
