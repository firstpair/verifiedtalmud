import VerifiedTalmud.Catalog
/-! 35b:4–6. Rabbi Hanina bar Pappa’s contradiction resolved: “you will gather your grain” holds when Israel does God’s will, “I will take back my grain” when it does not. Rabbi Yishmael: “gather your grain” teaches combining Torah with ordinary work. The first flag takes his view, the second reads Joshua literally. -/
namespace Talmud.WhoseGrainIsIt
open Catalog

def paragraph4 : List String := ["ר'", "חנינא", "בר", "פפא", "רמי", "כתיב", "(הושע", "ב,", "יא)", "ולקחתי", "דגני", "בעתו", "וגו'", "וכתיב", "(דברים", "יא,", "יד)", "ואספת", "דגנך", "וגו'"]
def paragraph5 : List String := ["ל\"ק", "כאן", "בזמן", "שישראל", "עושין", "רצונו", "של", "מקום", "כאן", "בזמן", "שאין", "ישראל", "עושין", "רצונו", "של", "מקום"]
def paragraph6 : List String := ["ת\"ר", "ואספת", "דגנך", "מה", "ת\"ל", "לפי", "שנא'", "(יהושע", "א,", "ח)", "לא", "ימוש", "ספר", "התורה", "הזה", "מפיך", "יכול", "דברים", "ככתבן", "ת\"ל", "ואספת", "דגנך", "הנהג", "בהן", "מנהג", "דרך", "ארץ", "דברי", "ר'", "ישמעאל"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev israelGathers (doesWill : Bool) (years : Nat) : Bool := doesWill && decide (0 < years)
abbrev mayWork (yishmaelView plainReading : Bool) := yishmaelView || !plainReading

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 1).take 3 = ["חנינא", "בר", "פפא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 65).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 21).take 7 = ["כאן", "בזמן", "שישראל", "עושין", "רצונו", "של", "מקום"]) ∧
    (israelGathers w 1 = w ∧ israelGathers w 0 = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 58).take 5 = ["הנהג", "בהן", "מנהג", "דרך", "ארץ"]) ∧
    (mayWork true p = true ∧ mayWork false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhoseGrainIsIt
