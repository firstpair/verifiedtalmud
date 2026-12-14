import VerifiedTalmud.Catalog
/-! 44b:11. The first flag selects Rabbi Yehuda’s view; the second says the defendant admitted part of the claim. Witnesses saw him enter the defendant’s domain whole and leave injured; the defendant denies injuring him, yet he swears and takes. Rabbi Yehuda requires a partial admission, as when he claims two injuries and the defendant admits one. -/
namespace Talmud.InjuredPartySwearsAndTakes
open Catalog

def words : List String := ["נחבל", "כיצד", "היו", "מעידים", "אותו", "שנכנס", "תחת", "ידו", "שלם", "ויצא", "חבול", "ואמר", "לו", "חבלת", "בי", "והוא", "אומר", "לא", "חבלתי", "הרי", "זה", "נשבע", "ונוטל", "רבי", "יהודה", "אומר", "עד", "שתהא", "שם", "מקצת", "הודאה", "כיצד", "אמר", "לו", "חבלת", "בי", "שתים", "והלה", "אומר", "לא", "חבלתי", "בך", "אלא", "אחת"]

abbrev injuredSwearsAndTakes (yehudaView partialAdmission : Bool) : Bool := !yehudaView || partialAdmission

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 4 = ["רבי", "יהודה", "אומר", "עד"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 4 = ["הרי", "זה", "נשבע", "ונוטל"]) ∧
    (injuredSwearsAndTakes false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 5 = ["עד", "שתהא", "שם", "מקצת", "הודאה"]) ∧
    (injuredSwearsAndTakes true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.InjuredPartySwearsAndTakes
