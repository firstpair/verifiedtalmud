import VerifiedTalmud.Catalog
/-! 17a:18–21. The first flag says Rabbi Eliezer’s view is followed, the second that the intent crosses kinds (to burn what is eaten, or eat what is burnt). Rabbi Asi, citing Rabbi Yoḥanan, explains that for Rabbi Eliezer intent from human consumption to the altar counts like intent of the same kind. Rabbi Eliezer is written in abbreviation and is not linked. The Rabbis do not draw that inference from the Torah’s calling burning “eating”, so for them crossed intent does not disqualify, while intent of the same kind does. -/
namespace Talmud.IntentFromHumanToAltarConsumption
open Catalog

def paragraph18 : List String := ["גמ׳", "א\"ר", "אסי", "א\"ר", "יוחנן", "מ\"ט", "דר\"א", "אמר", "קרא", "(ויקרא", "ז,", "יח)", "ואם", "האכל", "יאכל", "מבשר", "זבח", "שלמיו", "בשתי", "אכילות", "הכתוב", "מדבר", "אחד", "אכילת", "אדם", "ואחד", "אכילת", "מזבח", "לומר", "לך", "כשם", "שמחשבין", "באכילת", "אדם", "כך", "מחשבין", "באכילת", "מזבח"]
def paragraph19 : List String := ["וכשם", "שמחשבין", "מאכילת", "אדם", "לאכילת", "אדם", "ומאכילת", "מזבח", "לאכילת", "מזבח", "כך", "מחשבין", "מאכילת", "אדם", "למזבח", "ומאכילת", "מזבח", "לאדם"]
def paragraph20 : List String := ["מ\"ט", "מדאפקינהו", "רחמנא", "להקטרה", "בלשון", "אכילה"]
def paragraph21 : List String := ["ורבנן", "האי", "דאפקינהו", "רחמנא", "בלשון", "אכילה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
abbrev piggulByIntent (eliezerView crossKind : Bool) : Bool := eliezerView || !crossKind

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 2).take 1 = ["אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 48).take 5 = ["כך", "מחשבין", "מאכילת", "אדם", "למזבח"]) ∧
    (piggulByIntent true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 62).take 6 = ["ורבנן", "האי", "דאפקינהו", "רחמנא", "בלשון", "אכילה"]) ∧
    (piggulByIntent false true = false ∧ piggulByIntent false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntentFromHumanToAltarConsumption
