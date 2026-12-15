import VerifiedTalmud.Catalog
/-! 19b:3–4. He permits urinating by another’s wall, citing the verse “I will cut off from Ahab him who urinates against the wall”; the mishna’s three handbreadths concern waste water. The flags mark urine and poured waste water. One may not pour water beside another’s wall unless he keeps it at a distance; poured water must be distanced, whatever else applies. -/
namespace Talmud.WasteWaterNotUrineByTheWall
open Catalog

def paragraph3 : List String := ["ואת", "מי", "רגלים", "מן", "הכותל", "ג'", "טפחים", "וכו':", "אמר", "רבה", "בר", "בר", "חנה", "מותר", "לאדם", "להשתין", "מים", "בצד", "כותלו", "של", "חבירו", "דכתיב", "(מלכים", "א", "כא,", "כא)", "והכרתי", "לאחאב", "משתין", "בקיר", "ועצור", "ועזוב", "בישראל", "והא", "אנן", "תנן", "ואת", "מי", "רגלים", "מן", "הכותל", "שלשה", "טפחים", "התם", "בשופכין"]
def paragraph4 : List String := ["(תא", "שמע", "לא", "ישפוך", "אדם", "מים", "בצד", "כותלו", "של", "חבירו", "אלא", "אם", "כן", "הרחיק", "ממנו)"]

def words : List String := paragraph3 ++ paragraph4
abbrev mustDistance (urine pouredWaste : Bool) : Bool := pouredWaste

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 8).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «ahab» then decide ((words.drop 27).take 1 = ["לאחאב"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «ahab» = true ∧
     (words.drop 43).take 2 = ["התם", "בשופכין"]) ∧
    (mustDistance true false = false ∧ mustDistance false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «ahab» = true ∧
     (words.drop 47).take 8 = ["לא", "ישפוך", "אדם", "מים", "בצד", "כותלו", "של", "חבירו"]) ∧
    (mustDistance u true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.WasteWaterNotUrineByTheWall
