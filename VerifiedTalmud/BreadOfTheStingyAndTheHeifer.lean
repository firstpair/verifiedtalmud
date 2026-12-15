import VerifiedTalmud.Catalog
/-! 38b:12–14. Rabbi Yehoshua ben Levi counts one, “Do not eat”; Rav Naḥman bar Yitzḥak adds “nor desire”, making two. The flag marks counting the second verb; the number is the base count. They declare they did not send him off without food nor leave him without escort. The first flag is sending him without food; the second leaving him unescorted. -/
namespace Talmud.BreadOfTheStingyAndTheHeifer
open Catalog

def paragraph12 : List String := ["ואמר", "רבי", "יהושע", "בן", "לוי", "כל", "הנהנה", "מצרי", "העין", "עובר", "בלאו", "שנאמר", "(משלי", "כג,", "ו)", "אל", "תלחם", "את", "לחם", "רע", "עין", "וגו'", "כי", "כמו", "שער", "בנפשו", "כן", "הוא", "אכול", "ושתה", "יאמר", "לך", "וגו'", "רב", "נחמן", "בר", "יצחק", "אמר", "עובר", "בשני", "לאוין", "אל", "תלחם", "ואל", "תתאו"]
def paragraph13 : List String := ["וא\"ר", "יהושע", "בן", "לוי", "אין", "עגלה", "ערופה", "באה", "אלא", "בשביל", "צרי", "העין"]
def paragraph14 : List String := ["שנאמר", "(דברים", "כא,", "ז)", "וענו", "ואמרו", "ידינו", "לא", "שפכו", "את", "הדם", "הזה", "וכי", "על", "לבנו", "עלתה", "שזקני", "ב\"ד", "שופכי", "דמים", "הם", "אלא", "לא", "בא", "לידינו", "ופטרנוהו", "ולא", "ראינוהו", "והנחנוהו", "לא", "בא", "לידינו", "ופטרנוהו", "בלא", "מזונות", "לא", "ראינוהו", "והנחנוהו", "בלא", "לוייה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev prohibitionsBroken (countsDesire : Bool) (base : Nat) : Nat := if countsDesire then base + 1 else base
abbrev eldersAnswerable (sentWithoutFood leftWithoutEscort : Bool) := sentWithoutFood || leftWithoutEscort

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 33).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 38).take 7 = ["עובר", "בשני", "לאוין", "אל", "תלחם", "ואל", "תתאו"]) ∧
    (prohibitionsBroken true n = n + 1 ∧ prohibitionsBroken false n = n) := by
  refine ⟨by decide, ?_⟩
  simp [prohibitionsBroken]

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 86).take 6 = ["לא", "בא", "לידינו", "ופטרנוהו", "בלא", "מזונות"]) ∧
    (eldersAnswerable true e = true ∧ eldersAnswerable false e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BreadOfTheStingyAndTheHeifer
