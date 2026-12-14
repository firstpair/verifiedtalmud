import VerifiedTalmud.Catalog
/-! 13b:7–9. For Rabbi Shimon “and they shall lay” is needed for the act itself and is not counted; Rabbi Yehuda counts it as two more. The flag marks counting that word; the number counts the judges derived from the rest of the verse. Rabbi Shimon and Rabbi Yehuda are taken as the tannaim of the mishna, bar Yoḥai and bar Ilai. Rabbi Yoḥanan explains that the laying of hands by the Sages is the ordination of elders, which needs three. A court of a given size suffices when it has at least the required number. -/
namespace Talmud.ThreeOrFiveForLayingOfHands
open Catalog

def paragraph7 : List String := ["ור'", "שמעון", "הכתיב", "וסמכו", "ההוא", "מיבעי", "ליה", "לגופיה", "ורבי", "יהודה", "לגופיה", "לא", "צריך", "דאם", "כן", "דלא", "אתי", "וסמכו", "לדרשה", "ליכתוב", "זקני", "העדה", "ידיהם", "על", "ראש", "הפר"]
def paragraph8 : List String := ["ור'", "שמעון", "אי", "כתיב", "הכי", "הוה", "אמינא", "מאי", "על", "בסמוך", "ורבי", "יהודה", "גמר", "ראש", "ראש", "מעולה", "ור\"ש", "לא", "גמר", "ראש", "ראש", "מעולה"]
def paragraph9 : List String := ["תנא", "סמיכה", "וסמיכת", "זקנים", "בג'", "מאי", "סמיכה", "ומאי", "סמיכת", "זקנים", "א\"ר", "יוחנן", "מיסמך", "סבי"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev judges (countsLaying : Bool) (others : Nat) : Nat := others + (if countsLaying then 2 else 0)
abbrev enough (sitting required : Nat) : Bool := decide (required ≤ sitting)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 1 = ["שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 1 = ["יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 59).take 1 = ["יוחנן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 4 = ["ההוא", "מיבעי", "ליה", "לגופיה"]) ∧
    (judges false 3 = 3 ∧ judges true 3 = 5 ∧ judges true n = n + 2) := by
  refine ⟨by decide, ?_⟩
  simp [judges]

theorem consequence (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 60).take 2 = ["מיסמך", "סבי"]) ∧
    (enough n 3 = true ↔ 3 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [enough]

end Talmud.ThreeOrFiveForLayingOfHands
