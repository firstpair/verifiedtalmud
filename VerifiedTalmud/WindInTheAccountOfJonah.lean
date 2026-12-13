import VerifiedTalmud.Catalog
/-! 31b:9. Taking the indices to enumerate the other winds, the reading of the verse about Jonah excludes any one of them continuing to blow during the described wind. The suppression of every other wind stated in Rav Ḥisda’s explanation is equivalent to the absence of even one other active wind. This compares the quantifiers in the account. -/
namespace Talmud.WindInTheAccountOfJonah
open Catalog

def words : List String := ["א\"ל", "רבה", "אי", "הכי", "היינו", "דכתיב", "(יונה", "ד,", "ח)", "ותך", "השמש", "על", "ראש", "יונה", "ויתעלף", "אלא", "אמר", "רבה", "בשעה", "שמנשבת", "משתקת", "כל", "הרוחות", "מפניה", "והיינו", "דכתיב", "(איוב", "לז,", "יז)", "אשר", "בגדיך", "חמים", "בהשקט", "ארץ", "מדרום", "א\"ר", "תחליפא", "בר", "רב", "חסדא", "א\"ר", "חסדא", "אימתי", "בגדיך", "חמים", "בשעה", "שהשקיט", "ארץ", "מדרום", "שבשעה", "שמנשבת", "משתקת", "כל", "הרוחות", "מפניה"]

def silenced (winds : Nat → Bool) := ∀ i, winds i = false

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «jonah» then decide ((words.drop 13).take 2 = ["יונה", "ויתעלף"]) else
  if p = «rav-chisda» then decide ((words.drop 40).take 2 = ["א\"ר", "חסדא"]) else
  false

theorem textualCase (w : Nat → Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «jonah» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 9).take 6 = ["ותך", "השמש", "על", "ראש", "יונה", "ויתעלף"] ∧
     (words.drop 18).take 6 = ["בשעה", "שמנשבת", "משתקת", "כל", "הרוחות", "מפניה"]) ∧
    (silenced w → ¬∃ i, w i = true) := by
  refine ⟨by decide, ?_⟩
  rintro h ⟨i,hi⟩
  exact Bool.false_ne_true ((h i).symm.trans hi)

theorem consequence (w : Nat → Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «jonah» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 42).take 3 = ["אימתי", "בגדיך", "חמים"] ∧
     (words.drop 49).take 6 = ["שבשעה", "שמנשבת", "משתקת", "כל", "הרוחות", "מפניה"]) ∧
    ((¬∃ i, w i = true) → silenced w) := by
  refine ⟨by decide, ?_⟩
  intro h i
  cases e : w i
  · rfl
  · exact False.elim (h ⟨i,e⟩)

end Talmud.WindInTheAccountOfJonah
