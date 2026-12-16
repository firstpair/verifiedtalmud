import VerifiedTalmud.Catalog
/-! 130b:13–14. Use discrete times for the homeowner’s produce and the Levite’s tithe. The inference first clears the temporal test at separation itself. Distinguish timing from a particular priest’s enforceable right. The challenge raises gifts without an established claimant and the reply continues on 131a with prior possession. -/
namespace Talmud.TheTimeOfSeparationAndPayment
open Catalog

def paragraph13 : List String := ["תא", "שמע", "מנין", "לבעל", "הבית", "שאכל", "פירותיו", "טבלין", "וכן", "לוי", "שאכל", "מעשרותיו", "טבלים", "מנין", "שפטור", "מן", "התשלומין", "ת\"ל", "(ויקרא", "כב,", "טו)", "ולא", "יחללו", "את", "קדשי", "בני", "ישראל", "אשר", "ירימו", "אין", "לך", "בהן", "אלא", "משעת", "הרמה", "ואילך"]
def paragraph14 : List String := ["הא", "משעת", "הרמה", "ואילך", "מיהא", "משלם", "אמאי", "ליהוי", "כמזיק", "מתנות", "כהונה", "או", "שאכלן", "הכא", "נמי"]

def words : List String := paragraph13 ++ paragraph14
abbrev threshold165 (separation consumption : Nat) := separation ≤ consumption
abbrev claim165 (separation consumption : Nat) (right : Bool) := threshold165 separation consumption ∧ right = true

theorem textualCase (s t : Nat) :
    ((words.drop 3).take 10 = ["לבעל", "הבית", "שאכל", "פירותיו", "טבלין", "וכן", "לוי", "שאכל", "מעשרותיו", "טבלים"] ∧
     (words.drop 29).take 7 = ["אין", "לך", "בהן", "אלא", "משעת", "הרמה", "ואילך"]) ∧
    ((¬ threshold165 s t ∧ threshold165 s (t+1)) ↔ s = t+1) := by
  refine ⟨by decide, ?_⟩
  unfold threshold165
  omega

theorem consequence (s t : Nat) :
    ((words.drop 36).take 6 = ["הא", "משעת", "הרמה", "ואילך", "מיהא", "משלם"] ∧
     (words.drop 42).take 7 = ["אמאי", "ליהוי", "כמזיק", "מתנות", "כהונה", "או", "שאכלן"]) ∧
    (threshold165 s t → claim165 s t true ∧ ¬ claim165 s t false) := by
  refine ⟨by decide, ?_⟩
  intro h; exact ⟨⟨h,rfl⟩, fun k => Bool.false_ne_true k.2⟩

end Talmud.TheTimeOfSeparationAndPayment
