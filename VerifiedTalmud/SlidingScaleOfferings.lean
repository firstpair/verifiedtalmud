import VerifiedTalmud.Catalog
/-! 10b:7–10. Pairs count offerings replaced and brought in their place. Childbirth and purification preserve count, poverty adds one and extreme poverty removes one. Assume the quoted prices of a sela per lamb and a quarter dinar per pair, with four dinars per sela. Only this first price comparison is modeled. -/
namespace Talmud.SlidingScaleOfferings
open Catalog

def paragraph7 : List String := ["תניא", "אידך", "יש", "מביא", "אחד", "תחת", "אחד", "יש", "מביא", "שנים", "תחת", "שנים", "יש", "מביא", "שנים", "תחת", "אחד", "יש", "מביא", "אחד", "תחת", "שנים", "מכאן", "אתה", "למד", "לעשירית", "האיפה", "בפרוטה:"]
def paragraph8 : List String := ["יולדת", "מביאה", "אחת", "תחת", "אחת", "פרידה", "אחת", "ועוף", "תחת", "כבש", "מצורע", "שתי", "פרידין", "תחת", "שני", "כבשים", "שמיעת", "הקול", "ובטוי", "שפתים", "וטומאת", "מקדש", "וקדשיו", "מביאין", "ב'", "פרידין", "תחת", "כבשה", "אחת", "ומביאין", "בדלי", "דלות", "עשירית", "האיפה", "תחת", "שתי", "פרידין"]
def paragraph9 : List String := ["קתני", "מכאן", "אתה", "למד", "לעשירית", "האיפה", "שהיא", "בפרוטה", "מנלן", "דת\"ר", "האומר", "הרי", "עלי", "בסלע", "למזבח", "מביא", "כבש", "שאין", "דבר", "קרב", "בסלע", "אלא", "כבש"]
def paragraph10 : List String := ["ממאי", "מדאמר", "רחמנא", "(ויקרא", "ה,", "טו)", "איל", "אשם", "בכסף", "שקלים", "מכלל", "דכבש", "בן", "שנה", "בסלע", "מדכתיב", "(במדבר", "ו,", "יב)", "כבש", "בן", "שנתו", "ותנן", "עמדו", "קינין", "בו", "ביום", "ברבעתים"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
inductive Case where
  | childbirth | purification | poor | destitute
def exchange : Case → Nat × Nat
  | .childbirth => (1,1)
  | .purification => (2,2)
  | .poor => (1,2)
  | .destitute => (2,1)
def quarterDinarsForLambs (count : Nat) := count * 16

theorem textualCase (c : Case) :
    ((words.drop 2).take 20 = ["יש", "מביא", "אחד", "תחת", "אחד", "יש", "מביא", "שנים", "תחת", "שנים", "יש", "מביא", "שנים", "תחת", "אחד", "יש", "מביא", "אחד", "תחת", "שנים"] ∧
     (words.drop 60).take 5 = ["עשירית", "האיפה", "תחת", "שתי", "פרידין"]) ∧
    ((exchange c).1 = (exchange c).2 ↔ c = .childbirth ∨ c = .purification) := by
  refine ⟨by decide, ?_⟩
  cases c <;> simp [exchange]

theorem consequence (n : Nat) :
    ((words.drop 75).take 7 = ["האומר", "הרי", "עלי", "בסלע", "למזבח", "מביא", "כבש"] ∧
     (words.drop 111).take 5 = ["עמדו", "קינין", "בו", "ביום", "ברבעתים"]) ∧
    (quarterDinarsForLambs (n+1) = quarterDinarsForLambs n + 16) := by
  refine ⟨by decide, ?_⟩
  unfold quarterDinarsForLambs
  omega

end Talmud.SlidingScaleOfferings
