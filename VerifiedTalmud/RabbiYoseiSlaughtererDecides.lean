import VerifiedTalmud.Catalog
/-! 38b:7–8. The first flag says the ruling follows Rabbi Eliezer, the second that the animal is slaughtered for a gentile. Rabbi Eliezer holds that a gentile’s unspecified intent is for idol worship, so the slaughter is invalid. ר"א is the mishna’s Rabbi Eliezer (Chullin 2:7), as the English and the parallel mishna show. If even with consecrated animals, where intent disqualifies, everything follows the one performing the service, then with non-sacred animals everything follows the slaughterer; so slaughter for a gentile is valid in his view (the first flag false). -/
namespace Talmud.RabbiYoseiSlaughtererDecides
open Catalog

def paragraph7 : List String := ["מתני׳", "השוחט", "לעובד", "כוכבי'", "שחיטתו", "כשרה", "ור\"א", "פוסל", "אמר", "ר\"א", "אפילו", "שחטה", "לאכול", "לעובד", "כוכבים", "מחצר", "כבד", "שלה", "פסולה", "שסתם", "מחשבת", "עובד", "כוכבים", "לעבודת", "כוכבים"]
def paragraph8 : List String := ["א\"ר", "יוסי", "ק\"ו", "הדברים", "ומה", "במקום", "שהמחשבה", "פוסלת", "במוקדשין", "אין", "הכל", "הולך", "אלא", "אחר", "העובד", "מקום", "שאין", "מחשבה", "פוסלת", "בחולין", "אינו", "דין", "שלא", "יהא", "הכל", "הולך", "אלא", "אחר", "השוחט:"]

def words : List String := paragraph7 ++ paragraph8
abbrev slaughterValid (eliezerView forGentile : Bool) : Bool := !(eliezerView && forGentile)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 2 = ["ור\"א", "פוסל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 25).take 2 = ["א\"ר", "יוסי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 19).take 6 = ["שסתם", "מחשבת", "עובד", "כוכבים", "לעבודת", "כוכבים"]) ∧
    (slaughterValid true true = false ∧ slaughterValid e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 47).take 7 = ["שלא", "יהא", "הכל", "הולך", "אלא", "אחר", "השוחט:"]) ∧
    (slaughterValid false g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RabbiYoseiSlaughtererDecides
