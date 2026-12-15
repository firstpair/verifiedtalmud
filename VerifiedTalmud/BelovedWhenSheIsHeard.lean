import VerifiedTalmud.Catalog
/-! 17a:9. The first flag marks that God hears, the second that Israel pleads. She is beloved when her pleading voice is heard. The first flag marks poverty in mitzvot, the second merit. Even though poor in mitzvot, it is fitting that she be saved. -/
namespace Talmud.BelovedWhenSheIsHeard
open Catalog

def words : List String := ["דרש", "רבא", "מאי", "דכתיב", "אהבתי", "כי", "ישמע", "ה'", "אמרה", "כנסת", "ישראל", "לפני", "הקב\"ה", "רבש\"ע", "אימתי", "אני", "אהובה", "לפניך", "בזמן", "שאתה", "שומע", "קול", "תחנוני", "דלותי", "ולי", "יהושיע", "אע\"פ", "שדלה", "אני", "מן", "המצות", "לי", "נאה", "להושיע"]

abbrev beloved (heard pleading : Bool) : Bool := heard && pleading
abbrev fittingToSave (poorInMitzvot deserving : Bool) : Bool := poorInMitzvot || deserving

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 9 = ["אימתי", "אני", "אהובה", "לפניך", "בזמן", "שאתה", "שומע", "קול", "תחנוני"]) ∧
    (beloved true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 27).take 7 = ["שדלה", "אני", "מן", "המצות", "לי", "נאה", "להושיע"]) ∧
    (fittingToSave true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BelovedWhenSheIsHeard
