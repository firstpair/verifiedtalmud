import VerifiedTalmud.Catalog
/-! 62a:12–13. If night is not a time for tefillin the mitzva is time-bound, and women are exempt from time-bound positive mitzvot. The flags say night and Shabbat are excluded. Rabbi Meir holds that night and Shabbat are both times for tefillin, so the mitzva is not time-bound and women are obligated. Excluding either time would make it time-bound. -/
namespace Talmud.NightAndShabbatTimeForTefillin
open Catalog

def paragraph12 : List String := ["איתיביה", "אביי", "המוצא", "תפילין", "מכניסן", "זוג", "זוג", "אחד", "האיש", "ואחד", "האשה", "ואי", "אמרת", "נשים", "עם", "בפני", "עצמן", "הן", "והא", "מצות", "עשה", "שהזמן", "גרמא", "הוא", "וכל", "מצות", "עשה", "שהזמן", "גרמא", "נשים", "פטורות"]
def paragraph13 : List String := ["התם", "קסבר", "ר\"מ", "לילה", "זמן", "תפילין", "הוא", "ושבת", "זמן", "תפילין", "הוא", "הוה", "ליה", "מצות", "עשה", "שלא", "הזמן", "גרמא", "וכל", "מצות", "עשה", "שלא", "הזמן", "גרמא", "נשים", "חייבות"]

def words : List String := paragraph12 ++ paragraph13
abbrev timeBound (nightExempt shabbatExempt : Bool) : Bool := nightExempt || shabbatExempt
abbrev womenObligated (nightExempt shabbatExempt : Bool) : Bool := !timeBound nightExempt shabbatExempt

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["איתיביה", "אביי"]) else
  if p = «rabbi-meir» then decide ((words.drop 32).take 2 = ["קסבר", "ר\"מ"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 7 = ["וכל", "מצות", "עשה", "שהזמן", "גרמא", "נשים", "פטורות"]) ∧
    (womenObligated true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 32).take 6 = ["קסבר", "ר\"מ", "לילה", "זמן", "תפילין", "הוא"]) ∧
    (womenObligated false false = true ∧ womenObligated n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NightAndShabbatTimeForTefillin
