import VerifiedTalmud.Catalog
/-! 81b:1. A repeated clause functions first as a statement and then as a question. -/
namespace Talmud.RavinaPlaceChallenge
open Catalog

def words : List String := ["חסדא", "מהו", "להעלותם", "אחריו", "לגג", "א\"ל", "גדול", "כבוד", "הבריות", "שדוחה", "את", "לא", "תעשה", "שבתורה", "יתיב", "מרימר", "וקאמר", "לה", "להא", "שמעתא", "איתיביה", "רבינא", "למרימר", "ר'", "אליעזר", "אומר", "נוטל", "אדם", "קיסם", "משלפניו", "לחצות", "בו", "שיניו", "וחכמים", "אומרים", "לא", "יטול", "אלא", "מן", "האבוס", "של", "בהמה", "הכי", "השתא", "התם", "אדם", "קובע", "מקום", "לסעודה", "הכא", "אדם", "קובע", "מקום", "לבית", "הכסא"]

def objection (a b : Person) := if (a,b) = («ravina-(i)»,«rabbi-eliezer-b-hyrcanus») then (words.drop 26).take 7 else []
theorem exchange : objection «ravina-(i)» «rabbi-eliezer-b-hyrcanus» = ["נוטל","אדם","קיסם","משלפניו","לחצות","בו","שיניו"] ∧
    (words.drop 45).take 3 = (words.drop 50).take 3 := by decide
theorem contrast : (words.drop 48).take 1 = ["לסעודה"] ∧ words.drop 53 = ["לבית","הכסא"] ∧
    (objection «ravina-(i)» «rabbi-eliezer-b-hyrcanus»).length = 7 := by decide

end Talmud.RavinaPlaceChallenge
