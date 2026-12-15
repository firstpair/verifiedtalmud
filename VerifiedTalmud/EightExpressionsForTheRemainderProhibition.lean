import VerifiedTalmud.Catalog
/-! 57b:12–13. Count separate expressions in the question. The broad headings may overlap specific offerings in application. For each named remainder model just the cited derivation from a portion designated for fire. -/
namespace Talmud.EightExpressionsForTheRemainderProhibition
open Catalog

def paragraph12 : List String := ["תנו", "רבנן", "מנין", "למעלה", "מבשר", "חטאת", "ומבשר", "אשם", "ומבשר", "קדשי", "הקדשים", "ומקדשים", "קלים", "וממותר", "העומר", "וממותר", "שתי", "הלחם", "ומלחם", "הפנים", "ומשירי", "מנחות", "שהוא", "בלא", "תעשה"]
def paragraph13 : List String := ["ת\"ל", "(ויקרא", "ב,", "יא)", "כי", "כל", "שאור", "וכל", "דבש", "לא", "תקטירו", "ממנו", "אשה", "לה'", "כל", "שהוא", "ממנו", "לאישים", "הרי", "הוא", "בבל", "תקטירו"]

def words : List String := paragraph12 ++ paragraph13
inductive Heading where | sin | guilt | highest | lesser | omer | loaves | bread | meal deriving DecidableEq
abbrev meat := [Heading.sin,.guilt,.highest,.lesser]
abbrev grain := [Heading.omer,.loaves,.bread,.meal]
abbrev applies (h : Heading) (partForFire : Bool) := h ∈ meat ++ grain ∧ partForFire = true

theorem textualCase  :
    ((words.drop 4).take 9 = ["מבשר", "חטאת", "ומבשר", "אשם", "ומבשר", "קדשי", "הקדשים", "ומקדשים", "קלים"] ∧
     (words.drop 13).take 9 = ["וממותר", "העומר", "וממותר", "שתי", "הלחם", "ומלחם", "הפנים", "ומשירי", "מנחות"]) ∧
    ((meat ++ grain).length = 8 ∧ (meat ++ grain).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Heading) (f : Bool) :
    ((words.drop 39).take 8 = ["כל", "שהוא", "ממנו", "לאישים", "הרי", "הוא", "בבל", "תקטירו"]) ∧
    (applies h f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

end Talmud.EightExpressionsForTheRemainderProhibition
