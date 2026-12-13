import VerifiedTalmud.Catalog
/-! 62a:18–21. Record prior permission and subsequent liability separately in the order of the three reports. Each individual column merges a pair of opinions, while both columns together distinguish all three. The two exempt positions disagree over prior permission. The term used against Meir leaves open the distinction made explicit in the reply to the sages. -/
namespace Talmud.EliezerAndTheMeaningOfExempt
open Catalog

def paragraph18 : List String := ["ת\"ר", "לא", "תצא", "בכובלת", "ואם", "יצתה", "חייבת", "חטאת", "דברי", "ר\"מ", "וחכמים", "אומרים", "לא", "תצא", "ואם", "יצתה", "פטורה", "רבי", "אליעזר", "אומר", "יוצאה", "אשה", "בכובלת", "לכתחלה"]
def paragraph19 : List String := ["במאי", "קמיפלגי", "רבי", "מאיר", "סבר", "משאוי", "הוא", "ורבנן", "סברי", "תכשיט", "הוא", "ודילמא", "שלפא", "ומחויא", "ואתיא", "לאיתוייה", "ורבי", "אליעזר", "סבר", "מאן", "דרכה", "למירמיה", "אשה", "שריחה", "רע", "אשה", "שריחה", "רע", "לא", "שלפא", "ומחויא", "ולא", "אתיא", "לאתוייה", "ארבע", "אמות", "ברשות", "הרבים"]
def paragraph20 : List String := ["והתניא", "ר'", "אליעזר", "פוטר", "בכובלת", "ובצלוחית", "של", "פלייטון"]
def paragraph21 : List String := ["לא", "קשיא", "הא", "כי", "קאי", "אדרבי", "מאיר", "הא", "כי", "קאי", "אדרבנן", "כי", "קאי", "אדרבי", "מאיר", "דאמר", "חייב", "חטאת", "אמר", "ליה", "פטור", "כי", "קאי", "אדרבנן", "דאמרי", "פטור", "אבל", "אסור", "אמר", "איהו", "מותר", "לכתחלה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
def outcomes : List (Bool × Bool) := [(false,true),(false,false),(true,false)]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 26).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 2 = ["חייבת", "חטאת"] ∧
     (words.drop 14).take 3 = ["ואם", "יצתה", "פטורה"] ∧
     (words.drop 20).take 4 = ["יוצאה", "אשה", "בכובלת", "לכתחלה"]) ∧
    (outcomes.eraseDups.length = 3 ∧ (outcomes.map Prod.fst).eraseDups.length = 2 ∧ (outcomes.map Prod.snd).eraseDups.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 85).take 6 = ["דאמר", "חייב", "חטאת", "אמר", "ליה", "פטור"] ∧
     (words.drop 94).take 8 = ["דאמרי", "פטור", "אבל", "אסור", "אמר", "איהו", "מותר", "לכתחלה"]) ∧
    ((outcomes.filter (fun o => !o.2)).map Prod.fst = [false,true]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EliezerAndTheMeaningOfExempt
