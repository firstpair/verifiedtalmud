import VerifiedTalmud.Catalog
/-! 13a:12. Restrict attention to the case called a carcass here. Rabbi Ḥiyya bar Abba reports Rabbi Yoḥanan’s contrast with Rabbi Eliezer over presumed intent. Opposite presumptions agree about carrying and differ about benefit. Use the two cases Rabbi Ami contrasts. In this limited model the added intent is imputed to the sectarian case alone. Carrying the carcass and absence of the added prohibition can thus coexist. -/
namespace Talmud.CarcassAndBenefit
open Catalog

def words : List String := ["מתני׳", "שחיטת", "עובד", "כוכבים", "נבלה", "ומטמאה", "במשא:"]
def context13ap13 : List String := ["גמ׳", "נבלה", "אין", "איסור", "הנאה", "לא", "מאן", "תנא", "א\"ר", "חייא", "ברבי", "אבא", "א\"ר", "יוחנן", "דלא", "כרבי", "אליעזר", "דאי", "ר\"א", "האמר", "סתם", "מחשבת", "עובד", "כוכבים", "לעבודת", "כוכבים"]
def context13ap14 : List String := ["רבי", "אמי", "אמר", "הכי", "קתני", "שחיטת", "עובד", "כוכבים", "נבלה", "הא", "דמין", "לעבודת", "כוכבים", "תנינא", "להא", "דת\"ר", "שחיטת", "מין", "לעבודת", "כוכבים", "פיתו", "פת", "כותי", "יינו", "יין", "נסך", "ספריו", "ספרי", "קוסמין", "פירותיו", "טבלין", "וי\"א", "אף"]


def status (carcass cultIntent carried : Bool) := (carcass && carried, cultIntent)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((context13ap13.drop 9).take 3 = ["חייא", "ברבי", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context13ap13.drop 13).take 1 = ["יוחנן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context13ap13.drop 15).take 2 = ["כרבי", "אליעזר"]) else
  if p = «rabbi-ammi» then decide ((context13ap14.drop 0).take 2 = ["רבי", "אמי"]) else
  false

theorem differentConsequences (carried : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context13ap13.drop 1).take 5 = ["נבלה", "אין", "איסור", "הנאה", "לא"] ∧
     (words.drop 1).take 6 = ["שחיטת", "עובד", "כוכבים", "נבלה", "ומטמאה", "במשא:"]) ∧
    ((status true true carried).1 = (status true false carried).1 ∧ (status true true carried).2 ≠ (status true false carried).2) := by
  refine ⟨by decide, ?_⟩
  cases carried <;> decide

theorem distinction (sect carried : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (context13ap13.drop 1).take 5 = ["נבלה", "אין", "איסור", "הנאה", "לא"] ∧
     (words.drop 4).take 3 = ["נבלה", "ומטמאה", "במשא:"]) ∧
    (((status true sect carried).1 = true ∧ (status true sect carried).2 = false) ↔ carried = true ∧ sect = false) := by
  refine ⟨by decide, ?_⟩
  cases sect <;> cases carried <;> decide

end Talmud.CarcassAndBenefit
