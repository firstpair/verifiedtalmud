import VerifiedTalmud.Catalog
/-! 56b:9. Storage as one criterion for produce. The two views differ only about keeping produce by means of another substance. -/
namespace Talmud.TurnipsKeptWithHelp
open Catalog

def words : List String := ["א\"ר", "יהודה", "אמר", "רב", "הכא", "בראשי", "לפתות", "עסקינן", "ומכניסו", "לקיום", "ע\"י", "דבר", "אחר", "קמיפלגי", "מר", "סבר", "מכניסו", "לקיום", "ע\"י", "דבר", "אחר", "שמיה", "קיום", "ומר", "סבר", "לא", "שמיה", "קיום:"]

def named (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 2 = ["א\"ר", "יהודה"]) else
  if p = «rav» then decide ((words.drop 2).take 3 = ["אמר", "רב", "הכא"]) else
  false
def stored (acceptsHelp alone withHelp : Bool) := alone || (acceptsHelp && withHelp)

theorem dispute (a h : Bool) :
    named «rav-yehudah-b-yechezkel» = true ∧
    named «rav» = true ∧
    (words.drop 5).take 3 = ["בראשי", "לפתות", "עסקינן"] ∧
    (words.drop 8).take 6 = ["ומכניסו", "לקיום", "ע\"י", "דבר", "אחר", "קמיפלגי"] ∧
    (stored true a h ≠ stored false a h ↔ a = false ∧ h = true) := by
  cases a <;> cases h <;> decide

theorem positions :
    named «rav-yehudah-b-yechezkel» = true ∧
    named «rav» = true ∧
    (words.drop 21).take 2 = ["שמיה", "קיום"] ∧
    (words.drop 25).take 3 = ["לא", "שמיה", "קיום:"] ∧
    (stored true false true = true ∧ stored false false true = false) := by
  decide

end Talmud.TurnipsKeptWithHelp
