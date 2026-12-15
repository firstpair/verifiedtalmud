import VerifiedTalmud.Catalog
/-! 60b:12. A gentile threw a barrel into the vat in anger and the Sages deemed the wine fit. The first flag marks throwing in anger, the second handling that could be for libation; in anger, the wine is fit either way. The objector, “Rav Huna”, is left unnamed: the plain rav-huna entry is the earlier Amora, and this colleague of Rav Ashi cannot be identified safely. In anger, yes; not in anger, no: the inference is that wine handled in that way not in anger is unfit. -/
namespace Talmud.ThrownInAnger
open Catalog

def words : List String := ["איתיביה", "רב", "הונא", "לרב", "אשי", "נטל", "את", "החבית", "וזרקה", "בחמתו", "לבור", "זה", "היה", "מעשה", "בבית", "שאן", "והכשירו", "בחמתו", "אין", "שלא", "בחמתו", "לא"]

abbrev wineFit (inAnger touchedForLibation : Bool) : Bool := inAnger || !touchedForLibation

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 8).take 9 = ["וזרקה", "בחמתו", "לבור", "זה", "היה", "מעשה", "בבית", "שאן", "והכשירו"]) ∧
    (wineFit true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 17).take 5 = ["בחמתו", "אין", "שלא", "בחמתו", "לא"]) ∧
    (wineFit false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThrownInAnger
