import VerifiedTalmud.Catalog
/-! 11a:17–18. The first flag marks an animal bought or received as a gift, which is exempt. A lamb that reached a priest was given to him, so the case must be the Israelite’s own lamb. He sets aside ten lambs and tithes them; the tenth is the tithe and all remain his. -/
namespace Talmud.TenDoubtfulFirstbornDonkeys
open Catalog

def paragraph17 : List String := ["אחת", "ביכרה", "ואחת", "שלא", "ביכרה", "[כו']:", "ת\"ר", "כיצד", "אמרו", "נכנס", "לדיר", "להתעשר"]
def paragraph18 : List String := ["אי", "אתה", "יכול", "לומר", "בבא", "ליד", "כהן", "שהרי", "שנינו", "הלקוח", "ושניתן", "לו", "במתנה", "פטור", "ממעשר", "בהמה", "אלא", "בישראל", "שהיו", "לו", "עשרה", "ספק", "פטרי", "חמורים", "בתוך", "ביתו", "שמפריש", "עליהן", "עשרה", "שיין", "ומעשרן", "והן", "שלו"]

def words : List String := paragraph17 ++ paragraph18
abbrev tithed (boughtOrGiven israeliteOwner : Bool) := !boughtOrGiven && israeliteOwner

theorem textualCase (b i : Bool) :
    ((words.drop 9).take 3 = ["נכנס", "לדיר", "להתעשר"] ∧
     (words.drop 21).take 7 = ["הלקוח", "ושניתן", "לו", "במתנה", "פטור", "ממעשר", "בהמה"]) ∧
    (tithed b i = true ↔ (b = false ∧ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases i <;> decide

theorem consequence (lambs tithe : Nat) :
    ((words.drop 32).take 4 = ["עשרה", "ספק", "פטרי", "חמורים"]) ∧
    (lambs = 10 → 10 * tithe = lambs → tithe = 1 ∧ lambs - tithe = 9) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenDoubtfulFirstbornDonkeys
