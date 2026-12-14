import VerifiedTalmud.Catalog
/-! 13a:13–14. The first flag marks slaughter by a heretic, the second Rabbi Eliezer’s view that a gentile’s unspecified intent is for idolatry. On his view benefit would be forbidden as well, as Rabbi Ḥiyya bar Abba says in the name of Rabbi Yoḥanan. A gentile’s slaughter is a carcass, but a heretic’s is treated as idolatrous, as the baraita he cites states. -/
namespace Talmud.GentileSlaughterAndBenefit
open Catalog

def paragraph13 : List String := ["גמ׳", "נבלה", "אין", "איסור", "הנאה", "לא", "מאן", "תנא", "א\"ר", "חייא", "ברבי", "אבא", "א\"ר", "יוחנן", "דלא", "כרבי", "אליעזר", "דאי", "ר\"א", "האמר", "סתם", "מחשבת", "עובד", "כוכבים", "לעבודת", "כוכבים"]
def paragraph14 : List String := ["רבי", "אמי", "אמר", "הכי", "קתני", "שחיטת", "עובד", "כוכבים", "נבלה", "הא", "דמין", "לעבודת", "כוכבים", "תנינא", "להא", "דת\"ר", "שחיטת", "מין", "לעבודת", "כוכבים", "פיתו", "פת", "כותי", "יינו", "יין", "נסך", "ספריו", "ספרי", "קוסמין", "פירותיו", "טבלין", "וי\"א", "אף"]

def words : List String := paragraph13 ++ paragraph14
abbrev benefitForbidden (heretic eliezerView : Bool) := heretic || eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 9).take 3 = ["חייא", "ברבי", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 4 = ["יוחנן", "דלא", "כרבי", "אליעזר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 14).take 3 = ["דלא", "כרבי", "אליעזר"]) else
  if p = «rabbi-ammi» then decide ((words.drop 26).take 5 = ["רבי", "אמי", "אמר", "הכי", "קתני"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 20).take 6 = ["סתם", "מחשבת", "עובד", "כוכבים", "לעבודת", "כוכבים"]) ∧
    (benefitForbidden h true = true ∧ benefitForbidden false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 42).take 4 = ["שחיטת", "מין", "לעבודת", "כוכבים"]) ∧
    (benefitForbidden true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.GentileSlaughterAndBenefit
