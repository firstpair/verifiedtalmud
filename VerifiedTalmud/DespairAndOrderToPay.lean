import VerifiedTalmud.Catalog
/-! 68b:1, 68b:15–16, 68b:17. In the proposed argument assume ordinary despair. Then requiring despair does not change the result for that standard case. Take the owner’s dedication as removing the basis for the additional penalty. Once a court is involved, it matters whether the order itself already did so. Apply Rava’s contrast with a mere declaration of liability. A final direction to hand it over already ends the theft status for the later slaughter. -/
namespace Talmud.DespairAndOrderToPay
open Catalog

def paragraph1 : List String := ["תדע", "שסתם", "גניבה", "יאוש", "בעלים", "הוא"]
def paragraph15 : List String := ["והרי", "חזרה", "קרן", "לבעלים"]
def paragraph16 : List String := ["כשעמד", "בדין"]
def paragraph17 : List String := ["היכי", "דמי", "אי", "דאמרי", "צא", "תן", "לו", "מאי", "איריא", "הקדיש", "אפילו", "לא", "הקדיש", "נמי", "לא", "ליחייביה"]

def words : List String := paragraph1 ++ paragraph15 ++ paragraph16 ++ paragraph17
def context68ap26 : List String := ["ואף", "ר'", "אלעזר", "סבר", "חיוביה", "לאחר", "יאוש", "הוא", "דאמר", "ר'", "אלעזר"]
def context68bp9 : List String := ["איתיביה", "ר'", "יוחנן", "לריש", "לקיש", "גנב", "והקדיש", "ואחר", "כך", "טבח", "משלם", "תשלומי", "כפל", "ואינו", "משלם", "תשלומי", "ארבעה", "וחמשה"]
def context68bp12 : List String := ["א\"ל", "הכא", "במאי", "עסקינן", "כגון", "שהקדישוהו", "בעלים", "ביד", "גנב"]
def context68bp18 : List String := ["דאמר", "רבא", "צא", "תן", "לו", "טבח", "ומכר", "פטור", "מ\"ט"]
def context69ap1 : List String := ["חייב", "אתה", "ליתן", "לו", "טבח", "ומכר", "משלם", "תשלומי", "ארבעה", "וחמשה", "מ\"ט", "כיון", "דלא", "פסקה", "מילתא", "אכתי", "גנב", "הוא"]
def ordinaryCase (presumeDespair needsDespair : Bool) := !needsDespair || presumeDespair
def additional (finalOrder dedicate : Bool) := !finalOrder && !dedicate
def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context68ap26.drop 0).take 8 = ["ואף", "ר'", "אלעזר", "סבר", "חיוביה", "לאחר", "יאוש", "הוא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context68bp9.drop 3).take 2 = ["לריש", "לקיש"]) else
  if p = «rava» then decide ((context68bp18.drop 0).take 5 = ["דאמר", "רבא", "צא", "תן", "לו"]) else
  false

theorem ordinary  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 1).take 5 = ["שסתם", "גניבה", "יאוש", "בעלים", "הוא"]) ∧
    (ordinaryCase true true = ordinaryCase true false ∧ ordinaryCase false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem principal  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 4 = ["והרי", "חזרה", "קרן", "לבעלים"] ∧
     (words.drop 10).take 2 = ["כשעמד", "בדין"]) ∧
    (((context68bp12.drop 5).take 4 = ["שהקדישוהו", "בעלים", "ביד", "גנב"]) ∧ (additional false true = additional true true ∧ additional false false ≠ additional true false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem judgment (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 14).take 8 = ["אי", "דאמרי", "צא", "תן", "לו", "מאי", "איריא", "הקדיש"]) ∧
    (((context69ap1.drop 11).take 7 = ["כיון", "דלא", "פסקה", "מילתא", "אכתי", "גנב", "הוא"]) ∧ (additional true d = false ∧ additional false d = !d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DespairAndOrderToPay
