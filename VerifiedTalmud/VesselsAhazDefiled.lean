import VerifiedTalmud.Catalog
/-! 52b:6–7. The objection reads “we prepared” as immersion and “we sanctified” as rededication of the very vessels Ahaz had used for idolatry. The first flag is immersion; the second rededication. “We prepared” means they were stored away and “we sanctified” means other vessels were consecrated in their place, so the defiled vessels were not reused. -/
namespace Talmud.VesselsAhazDefiled
open Catalog

def paragraph6 : List String := ["איתיביה", "(דברי", "הימים", "ב", "כט,", "יט)", "כל", "הכלים", "אשר", "הזניח", "המלך", "אחז", "במלכותו", "במעלו", "הכנו", "והקדשנו", "מאי", "לאו", "הכנו", "דאטבלינהו", "הקדשנו", "דאקדישננהו"]
def paragraph7 : List String := ["א\"ל", "ברוך", "אתה", "לשמים", "שהחזרת", "לי", "אבדתי", "הכנו", "שגנזנום", "והקדשנו", "שהקדשנו", "אחרים", "תחתיהם"]

def words : List String := paragraph6 ++ paragraph7
abbrev objectorReads (immersed reconsecrated : Bool) := immersed && reconsecrated
abbrev answerReads (sequestered replaced : Bool) := sequestered && replaced

theorem textualCase (r : Bool) :
    ((words.drop 18).take 4 = ["הכנו", "דאטבלינהו", "הקדשנו", "דאקדישננהו"]) ∧
    (objectorReads true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    ((words.drop 29).take 6 = ["הכנו", "שגנזנום", "והקדשנו", "שהקדשנו", "אחרים", "תחתיהם"]) ∧
    (answerReads s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VesselsAhazDefiled
