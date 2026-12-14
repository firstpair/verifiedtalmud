import VerifiedTalmud.Catalog
/-! 46a:10–11. A true flag means the hairs are still present. The condition is added by Rabbi Kruspedai son of Rabbi Shabbetai, who has no catalog entry. The baraita writes nine and twelve with numeral letters. The extra day is left out of this count. -/
namespace Talmud.MoleStillPresent
open Catalog

def paragraph10 : List String := ["רבי", "יוסי", "ברבי", "יהודה", "אומר", "סימן", "א\"ר", "כרוספדאי", "בריה", "דרבי", "שבתאי", "והוא", "שעודן", "בו"]
def paragraph11 : List String := ["תניא", "נמי", "הכי", "בן", "ט'", "שנים", "ויום", "אחד", "שהביא", "ב'", "שערות", "שומא", "מבן", "ט'", "ועד", "י\"ב", "שנה", "ויום", "אחד", "ועודן", "בו", "שומא", "ר'", "יוסי", "בר'", "יהודה", "אומר", "סימן"]

def words : List String := paragraph10 ++ paragraph11
abbrev sign (present : Bool) := present

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 1).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 11).take 3 = ["והוא", "שעודן", "בו"]) ∧
    (sign p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (lo hi : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 33).take 3 = ["ועודן", "בו", "שומא"]) ∧
    (lo = 9 → hi = 12 → hi - lo = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MoleStillPresent
