import VerifiedTalmud.Catalog
/-! 65a:6–8. Each mishap removes the counterpart as well, on Rabbi Yehuda’s statement. The Gemara accepts this half because the rite of the blood is not yet done. -/
namespace Talmud.BloodAndScapegoat
open Catalog

def paragraph6 : List String := ["ואיכא", "דקא", "מותיב", "הכי", "ועוד", "אמר", "ר'", "יהודה", "נשפך", "הדם", "ימות", "המשתלח", "מת", "המשתלח", "ישפך", "הדם"]
def paragraph7 : List String := ["בשלמא", "לרב", "רישא", "פליגי", "בחטאת", "צבור", "וסיפא", "פליגי", "בבעלי", "חיים", "אלא", "לרבי", "יוחנן", "מאי", "ועוד", "קשיא"]
def paragraph8 : List String := ["ועוד", "אמר", "רבי", "יהודה", "נשפך", "הדם", "ימות", "המשתלח", "בשלמא", "נשפך", "הדם", "ימות", "המשתלח", "דאכתי", "לא", "איתעביד", "מצותיה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev otherLost (bloodSpilled goatDied : Bool) := bloodSpilled || goatDied

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 17).take 1 = ["לרב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 1 = ["יוחנן"]) else
  false

theorem textualCase (b g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 8 = ["נשפך", "הדם", "ימות", "המשתלח", "מת", "המשתלח", "ישפך", "הדם"]) ∧
    (otherLost b g = false ↔ b = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 4 = ["דאכתי", "לא", "איתעביד", "מצותיה"]) ∧
    (otherLost true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.BloodAndScapegoat
