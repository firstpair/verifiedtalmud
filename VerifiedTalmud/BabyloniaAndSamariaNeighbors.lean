import VerifiedTalmud.Catalog
/-! 18b:17–18. Rabbi Yirmeya ben Elazar: since the Temple was destroyed it is enough for the world to use two letters, yod and heh, of the four-letter name. City 0 is Babylonia, city 1 Samaria. When Babylonia was cursed its neighbors were cursed; when Samaria was cursed its neighbors were blessed. -/
namespace Talmud.BabyloniaAndSamariaNeighbors
open Catalog

def paragraph17 : List String := ["ואמר", "רבי", "ירמיה", "בן", "אלעזר", "מיום", "שחרב", "בית", "המקדש", "דיו", "לעולם", "שישתמש", "בשתי", "אותיות", "שנאמר", "(תהלים", "קנ,", "ו)", "כל", "הנשמה", "תהלל", "יה", "הללויה"]
def paragraph18 : List String := ["ואמר", "רבי", "ירמיה", "בן", "אלעזר", "נתקללה", "בבל", "נתקללו", "שכיניה", "נתקללה", "שומרון", "נתברכו", "שכיניה", "נתקללה", "בבל", "נתקללו", "שכיניה", "דכתיב", "(ישעיהו", "יד,", "כג)", "ושמתיה", "למורש", "קיפוד", "ואגמי", "מים", "נתקללה", "שומרון", "נתברכו", "שכיניה", "דכתיב", "(מיכה", "א,", "ו)", "ושמתי", "שומרון", "לעי", "השדה"]

def words : List String := paragraph17 ++ paragraph18
abbrev lettersUsed (templeDestroyed : Bool) : Nat := if templeDestroyed then 2 else 4
abbrev neighborsBlessed (cursed : Bool) (city : Nat) : Bool := cursed && city == 1

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jeremiah-b-eleazar» then decide ((words.drop 0).take 5 = ["ואמר", "רבי", "ירמיה", "בן", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     (words.drop 9).take 5 = ["דיו", "לעולם", "שישתמש", "בשתי", "אותיות"]) ∧
    (lettersUsed true = 2 ∧ lettersUsed false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     (words.drop 32).take 4 = ["נתקללה", "שומרון", "נתברכו", "שכיניה"]) ∧
    (neighborsBlessed true 1 = true ∧ neighborsBlessed true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BabyloniaAndSamariaNeighbors
