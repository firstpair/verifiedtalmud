import VerifiedTalmud.Catalog
/-! 28b:11–12. Rabbi Shimon needs no verse: such a person is no worse than the uncircumcised, who is barred only from the Passover offering, not matza and maror. The flags mark impurity or distance and being uncircumcised; the result is always yes. Rabbi Yehuda uses “in the evening you shall eat” for the impure and distant, since one might think they lose matza with the offering; Rabbi Shimon needs none. The flag selects Rabbi Shimon’s view. -/
namespace Talmud.ImpureAndDistantStillEatMatza
open Catalog

def paragraph11 : List String := ["ור'", "שמעון", "לקובעו", "חובה", "מנא", "ליה", "נפקא", "ליה", "(שמות", "יב,", "יח)", "מבערב", "תאכלו", "ור'", "יהודה", "מיבעי", "לי'", "לטמא", "ושהיה", "בדרך", "רחוקה", "סלקא", "דעתך", "אמינא", "הואיל", "ובפסח", "לא", "יאכל", "מצה", "ומרור", "נמי", "לא", "ניכול", "קמ\"ל"]
def paragraph12 : List String := ["ור'", "שמעון", "טמא", "ושהיה", "בדרך", "רחוקה", "לא", "איצטריך", "קרא", "דלא", "גרע", "מערל", "ובן", "נכר", "דכתיב", "(שמות", "יב,", "מח)", "וכל", "ערל", "לא", "יאכל", "בו", "בו", "הוא", "אינו", "אוכל", "אבל", "אוכל", "הוא", "במצה", "ובמרור", "ורבי", "יהודה", "כתיב", "בהאי", "וכתיב", "בהאי"]

def words : List String := paragraph11 ++ paragraph12
abbrev eatsMatza (impureOrDistant uncircumcised : Bool) : Bool := (impureOrDistant || uncircumcised) || !(impureOrDistant || uncircumcised)
abbrev needsVerse (shimonView : Bool) : Bool := !shimonView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["ור'", "שמעון", "לקובעו"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 3 = ["ור'", "יהודה", "מיבעי"]) else
  false

theorem textualCase (i u : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 43).take 5 = ["דלא", "גרע", "מערל", "ובן", "נכר"]) ∧
    (eatsMatza i u = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases u <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 5 = ["ור'", "יהודה", "מיבעי", "לי'", "לטמא"]) ∧
    (needsVerse false = true ∧ needsVerse true = false ∧ needsVerse s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ImpureAndDistantStillEatMatza
