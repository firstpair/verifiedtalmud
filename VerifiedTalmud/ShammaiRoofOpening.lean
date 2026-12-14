import VerifiedTalmud.Catalog
/-! 15a:16–17. The flags record removing part of the plaster and placing covering above the bed. The report is cited by Mar Zutra as an objection. Split the wall into a breached part a and a remaining part b in one unit. The greater part means more than half. -/
namespace Talmud.ShammaiRoofOpening
open Catalog

def paragraph16 : List String := ["מתיב", "מר", "זוטרא", "מעשה", "וילדה", "כלתו", "של", "שמאי", "הזקן", "ופיחת", "את", "המעזיבה", "וסיכך", "על", "גבי", "מטה", "בשביל", "קטן", "ש\"מ", "עשו", "התם", "הרואה", "אומר", "לאפושי", "אויר", "קעביד"]
def paragraph17 : List String := ["מתיב", "מר", "זוטרא", "מעשה", "בשוקת", "יהוא", "שהיתה", "בירושלים", "והיתה", "נקובה", "למקוה", "וכל", "טהרות", "שהיו", "בירושלים", "נעשים", "על", "גבה", "ושלחו", "בית", "שמאי", "והרחיבוה", "שבית", "שמאי", "אומרים", "עד", "שתיפחת", "ברובה"]

def words : List String := paragraph16 ++ paragraph17
abbrev roofed (opened covered : Bool) := opened && covered

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 1).take 2 = ["מר", "זוטרא"]) else
  if p = «shammai» then decide ((words.drop 7).take 1 = ["שמאי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «shammai» = true ∧
     (words.drop 9).take 9 = ["ופיחת", "את", "המעזיבה", "וסיכך", "על", "גבי", "מטה", "בשביל", "קטן"]) ∧
    (roofed a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (w a b : Nat) :
    (inPassage «mar-zutra» = true ∧
     inPassage «shammai» = true ∧
     (words.drop 48).take 6 = ["שבית", "שמאי", "אומרים", "עד", "שתיפחת", "ברובה"]) ∧
    (w = a + b → (b < a ↔ w < 2*a)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ShammaiRoofOpening
