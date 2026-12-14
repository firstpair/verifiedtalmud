import VerifiedTalmud.Catalog
/-! 47a:8–9. The first flag records acquisition to remove produce from tithes; the second takes Rabbah’s view. He acquires to dig pits, but not to remove tithes. The opposing view is cited by abbreviation and not named. Your grain, not a gentile’s grain: he does acquire to remove tithes, but not to dig. -/
namespace Talmud.GentileOwnershipInTheLand
open Catalog

def paragraph8 : List String := ["גמ׳", "אמר", "רבה", "אע\"פ", "שאין", "קנין", "לעובד", "כוכבים", "בארץ", "ישראל", "להפקיע", "מידי", "מעשר", "שנאמר", "(ויקרא", "כה,", "כג)", "כי", "לי", "הארץ", "לי", "קדושת", "הארץ", "אבל", "יש", "קנין", "לעובד", "כוכבים", "בא\"י", "לחפור", "בה", "בורות", "שיחין", "ומערות", "שנאמר", "(תהלים", "קטו,", "טז)", "השמים", "שמים", "לה'", "והארץ", "נתן", "לבני", "אדם"]
def paragraph9 : List String := ["ור\"א", "אומר", "אע\"פ", "שיש", "קנין", "לעובד", "כוכבים", "בא\"י", "להפקיע", "מידי", "מעשר", "שנאמר", "דגנך", "ולא", "דגן", "עובד", "כוכבים", "אבל", "אין", "קנין", "לעובד", "כוכבים", "בא\"י", "לחפור", "בה", "בורות", "שיחין", "ומערות", "שנאמר", "לה'", "הארץ"]

def words : List String := paragraph8 ++ paragraph9
abbrev gentileAcquires (forTithes rabbaView : Bool) := if rabbaView then !forTithes else forTithes

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["גמ׳", "אמר", "רבה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 17).take 6 = ["כי", "לי", "הארץ", "לי", "קדושת", "הארץ"]) ∧
    (gentileAcquires t true = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 57).take 5 = ["דגנך", "ולא", "דגן", "עובד", "כוכבים"]) ∧
    (gentileAcquires t false = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.GentileOwnershipInTheLand
