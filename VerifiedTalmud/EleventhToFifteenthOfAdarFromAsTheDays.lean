import VerifiedTalmud.Catalog
/-! 2a:14–17. The number counts the extra days added by the plural “days” of “as the days”: two, the eleventh and twelfth, so the earliest day of reading is the eleventh of Adar. The number is a day of Adar. The thirteenth is a time of assembly for all and needs no inclusion, so the extra days must be earlier. (The speaker, written אר״ש בר יצחק, is not linked.) Rav Shemen bar Abba derives the dates from “in their times” instead. -/
namespace Talmud.EleventhToFifteenthOfAdarFromAsTheDays
open Catalog

def paragraph14 : List String := ["ור'", "שמואל", "בר", "נחמני", "אמר", "אמר", "קרא", "(אסתר", "ט,", "כב)", "כימים", "אשר", "נחו", "בהם", "היהודים", "ימים", "כימים", "לרבות", "י\"א", "וי\"ב"]
def paragraph15 : List String := ["ואימא", "תריסר", "ותליסר", "אר\"ש", "בר", "יצחק", "י\"ג", "זמן", "קהילה", "לכל", "היא", "ולא", "צריך", "לרבויי", "ואימא", "שיתסר", "ושיבסר", "ולא", "יעבור", "כתיב"]
def paragraph16 : List String := ["ר\"ש", "בר", "נחמני", "מ\"ט", "לא", "אמר", "מבזמניהם", "זמן", "זמנם", "זמניהם", "לא", "משמע", "ליה"]
def paragraph17 : List String := ["ורב", "שמן", "בר", "אבא", "מ\"ט", "לא", "אמר", "מכימים", "אמר", "לך", "ההוא", "לדורות", "הוא", "דכתיב"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev earliestDay (extraDays : Nat) : Nat := 13 - extraDays
abbrev needsInclusion (day : Nat) : Bool := decide (day < 13)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 0).take 4 = ["ור'", "שמואל", "בר", "נחמני"]) else
  if p = «rav-shemen-bar-abba» then decide ((words.drop 53).take 4 = ["ורב", "שמן", "בר", "אבא"]) else
  false

theorem textualCase (e : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     (words.drop 15).take 5 = ["ימים", "כימים", "לרבות", "י\"א", "וי\"ב"]) ∧
    (e = 2 → earliestDay e = 11) := by
  refine ⟨by decide, ?_⟩
  unfold earliestDay
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     (words.drop 26).take 8 = ["י\"ג", "זמן", "קהילה", "לכל", "היא", "ולא", "צריך", "לרבויי"]) ∧
    (needsInclusion (13 + n) = false ∧ needsInclusion 11 = true ∧ needsInclusion 12 = true) := by
  refine ⟨by decide, ?_⟩
  simp [needsInclusion]

end Talmud.EleventhToFifteenthOfAdarFromAsTheDays
