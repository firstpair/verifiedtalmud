import VerifiedTalmud.Catalog
/-! 3a:3. For the objection as posed, treat annulment of the underlying betrothal as a distinct route to release. It changes the continuing bond only absent an effective divorce. In Ravina’s question to Rav Ashi, take the money case as explained. The additional reclassification of the act addresses betrothal by intercourse. -/
namespace Talmud.AnnulmentAndTheModeOfBetrothal
open Catalog

def words : List String := ["אין", "כל", "דמקדש", "אדעתא", "דרבנן", "מקדש", "ואפקעינהו", "רבנן", "לקידושי", "מיניה"]

def context3ap4 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "תינח", "קדיש", "בכספא", "קדיש", "בביאה", "מאי", "איכא", "למימר", "שויוה", "רבנן", "לבעילתו", "בעילת", "זנות"]
def context3ap2 : List String := ["ומי", "איכא", "מידי", "דמדאורייתא", "לא", "להוי", "גט", "ומשום", "צנועות", "ומשום", "פרוצות", "שרינן", "אשת", "איש", "לעלמא"]
def remains (validDivorce annul : Bool) := !validDivorce && !annul
def annulled (money reclassify : Bool) := money || reclassify
def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context3ap4.drop 2).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((context3ap4.drop 3).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (valid : Bool) :
    ((words.drop 1).take 9 = ["כל", "דמקדש", "אדעתא", "דרבנן", "מקדש", "ואפקעינהו", "רבנן", "לקידושי", "מיניה"]) ∧
    (((context3ap2.drop 3).take 4 = ["דמדאורייתא", "לא", "להוי", "גט"]) ∧ (remains valid true ≠ remains valid false ↔ valid = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases valid <;> decide

theorem consequence (money : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 4 = ["ואפקעינהו", "רבנן", "לקידושי", "מיניה"]) ∧
    (((context3ap4.drop 5).take 8 = ["תינח", "קדיש", "בכספא", "קדיש", "בביאה", "מאי", "איכא", "למימר"] ∧ (context3ap4.drop 13).take 5 = ["שויוה", "רבנן", "לבעילתו", "בעילת", "זנות"]) ∧ (annulled money true ≠ annulled money false ↔ money = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases money <;> decide

end Talmud.AnnulmentAndTheModeOfBetrothal
