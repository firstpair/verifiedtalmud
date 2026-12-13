import VerifiedTalmud.Catalog
/-! 29b:22–23. Index the regular reading and the new moon reading by zero and one. Only the Adar alternative could identify the special reading with the new moon selection. The Hanukkah reading is distinct in either case. Tevet requires three distinct readings under both assignments. Adar and Tevet both require three exactly when the Adar overlap is rejected. -/
namespace Talmud.NappahaAndTheThirdScroll
open Catalog

def paragraph22 : List String := ["א\"ר", "יצחק", "נפחא", "ר\"ח", "אדר", "שחל", "להיות", "בשבת", "מוציאין", "שלש", "תורות", "וקורין", "בהן", "אחד", "בעניינו", "של", "יום", "ואחד", "בשל", "ר\"ח", "ואחד", "בכי", "תשא", "וא\"ר", "יצחק", "נפחא", "ר\"ח", "טבת", "שחל", "להיות", "בשבת", "מביאין", "שלש", "תורות", "וקורין", "בהן", "אחד", "בעניינו", "של", "יום", "ואחד", "בדראש", "חודש", "ואחד", "בחנוכה"]
def paragraph23 : List String := ["וצריכא", "דאי", "איתמר", "בהא", "בהא", "קאמר", "ר'", "יצחק", "אבל", "בהך", "כרב", "ס\"ל", "דאמר", "פרשת", "שקלים", "את", "קרבני", "לחמי", "ובשתי", "תורות", "סגי", "קמ\"ל"]

def words : List String := paragraph22 ++ paragraph23
def readings (adar overlaps : Bool) := [0,1,if adar then (if overlaps then 1 else 2) else 3]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 1).take 2 = ["יצחק", "נפחא"]) else
  if p = «rav» then decide ((words.drop 55).take 1 = ["כרב"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 5 = ["ר\"ח", "אדר", "שחל", "להיות", "בשבת"] ∧
     (words.drop 20).take 3 = ["ואחד", "בכי", "תשא"] ∧
     (words.drop 26).take 5 = ["ר\"ח", "טבת", "שחל", "להיות", "בשבת"] ∧
     (words.drop 43).take 2 = ["ואחד", "בחנוכה"]) ∧
    ((readings a true).eraseDups.length ≠ (readings a false).eraseDups.length ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 3 = ["ואחד", "בשל", "ר\"ח"] ∧
     (words.drop 58).take 5 = ["פרשת", "שקלים", "את", "קרבני", "לחמי"] ∧
     (words.drop 63).take 3 = ["ובשתי", "תורות", "סגי"]) ∧
    (((readings true o).eraseDups.length = 3 ∧ (readings false o).eraseDups.length = 3) ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.NappahaAndTheThirdScroll
