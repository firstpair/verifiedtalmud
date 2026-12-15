import VerifiedTalmud.Catalog
/-! 20b:10. The flags mark that the person is bound by “keep” and that she is a woman. Rava derives from “remember” and “keep” that whoever is bound by keeping is bound by remembering. The flags mark that the mitzva is time-bound and that remember is linked to keep. Despite the time-bound exemption women are obligated because of the link. -/
namespace Talmud.RememberAndKeepForWomen
open Catalog

def words : List String := ["אלא", "אמר", "רבא", "אמר", "קרא", "(שמות", "כ,", "ז)", "זכור", "(דברים", "ה,", "יא)", "ושמור", "כל", "שישנו", "בשמירה", "ישנו", "בזכירה", "והני", "נשי", "הואיל", "ואיתנהו", "בשמירה", "איתנהו", "בזכירה"]

abbrev obligatedKiddush (inShamor isWoman : Bool) : Bool := inShamor || !isWoman
abbrev womenObligated (timeBound zachorShamor : Bool) : Bool := zachorShamor || !timeBound

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 5 = ["כל", "שישנו", "בשמירה", "ישנו", "בזכירה"]) ∧
    (obligatedKiddush true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (z : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 5 = ["והני", "נשי", "הואיל", "ואיתנהו", "בשמירה"]) ∧
    (womenObligated true z = z) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.RememberAndKeepForWomen
