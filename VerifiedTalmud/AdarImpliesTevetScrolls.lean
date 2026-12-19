import VerifiedTalmud.Catalog
/-! 29b:24. On Shabbat and the new moon, assume the additional Tevet reading is distinct. A three-scroll ruling in Adar also excludes combining the readings there, and implies the Tevet count. Read the explicit ruling of Rabbi Yitzḥak Nappaḥa as Adar. Tevet alone would leave open Rav’s alternative for Shekalim. -/
namespace Talmud.AdarImpliesTevetScrolls
open Catalog

def words : List String := ["ולימא", "הא", "ולא", "בעיא", "הך", "חדא", "מכלל", "חבירתה", "איתמר"]

def context29bp22 : List String := ["א\"ר", "יצחק", "נפחא", "ר\"ח", "אדר", "שחל", "להיות", "בשבת", "מוציאין", "שלש", "תורות", "וקורין", "בהן", "אחד", "בעניינו", "של", "יום", "ואחד", "בשל", "ר\"ח", "ואחד", "בכי", "תשא", "וא\"ר", "יצחק", "נפחא", "ר\"ח", "טבת", "שחל", "להיות", "בשבת", "מביאין", "שלש", "תורות", "וקורין", "בהן", "אחד", "בעניינו", "של", "יום", "ואחד", "בדראש", "חודש", "ואחד", "בחנוכה"]
def context29bp23 : List String := ["וצריכא", "דאי", "איתמר", "בהא", "בהא", "קאמר", "ר'", "יצחק", "אבל", "בהך", "כרב", "ס\"ל", "דאמר", "פרשת", "שקלים", "את", "קרבני", "לחמי", "ובשתי", "תורות", "סגי", "קמ\"ל"]
def scrolls (adar separateReading : Bool) : Nat :=
  if adar && !separateReading then 2 else 3
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-nappaha» then decide ((context29bp22.drop 1).take 2 = ["יצחק", "נפחא"]) else
  if p = «rav» then decide ((context29bp23.drop 10).take 2 = ["כרב", "ס\"ל"]) else
  false

theorem textualCase (distinct : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["ולימא", "הא", "ולא", "בעיא", "הך"]) ∧
    (((context29bp22.drop 13).take 10 = ["אחד", "בעניינו", "של", "יום", "ואחד", "בשל", "ר\"ח", "ואחד", "בכי", "תשא"]) ∧ (scrolls true distinct = 3 → distinct = true ∧ scrolls false distinct = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases distinct <;> decide

theorem consequence  :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 4 = ["חדא", "מכלל", "חבירתה", "איתמר"]) ∧
    (((context29bp22.drop 13).take 10 = ["אחד", "בעניינו", "של", "יום", "ואחד", "בשל", "ר\"ח", "ואחד", "בכי", "תשא"]) ∧ (scrolls false false = 3 ∧ scrolls true false = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdarImpliesTevetScrolls
