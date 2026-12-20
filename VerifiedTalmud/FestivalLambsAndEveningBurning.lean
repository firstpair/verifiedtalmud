import VerifiedTalmud.Catalog
/-! 20b:14. The objection brings the lambs as a comparison for an improper slaughter. Assuming the altar parts are available for evening, Rava’s reason of permitting food and Rabba bar Rav Huna’s evening reason diverge exactly when the meat cannot be eaten. For the stated Shabbat case take advance permission to be absent. The continuation allows acceptance after sprinkling with evening burning stipulated, and separately entertains different rabbinic restrictions on Shabbat and a Festival. -/
namespace Talmud.FestivalLambsAndEveningBurning
open Catalog

def words : List String := ["מיתיבי", "כבשי", "עצרת", "ששחטן", "שלא", "לשמן", "או", "ששחטן", "בין", "לפני", "זמנן", "בין", "לאחר", "זמנן", "הדם", "יזרק", "והבשר", "יאכל", "ואם", "היתה", "שבת", "לא", "יזרוק", "ואם", "זרק"]
def context20bp12 : List String := ["איבעיא", "להו", "לדברי", "האומר", "נדרים", "ונדבות", "אין", "קרבין", "בי\"ט", "עבר", "ושחט", "מאי", "רבא", "אמר", "זורק", "את", "הדם", "על", "מנת", "להתיר", "בשר", "באכילה", "רבה", "בר", "רב", "הונא", "אמר", "זורק", "את", "הדם", "על", "מנת", "להקטיר", "אימורין", "לערב"]
def context20bp13 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "נטמא", "בשר", "או", "שאבד", "לרבא", "לא", "זריק", "לרבה", "בר", "רב", "הונא", "זריק"]
def context21ap1 : List String := ["הורצה", "על", "מנת", "להקטיר", "אימורין", "לערב", "אם", "זרק", "דיעבד", "אין", "לכתחלה", "לא", "בשלמא", "לרבא", "ניחא", "אלא", "לרבה", "בר", "רב", "הונא", "קשיא", "קשיא", "ואיבעית", "אימא", "שאני", "שבות", "שבת", "משבות", "י\"ט:"]


def permit (eveningSuffices meatUsable : Bool) := meatUsable || eveningSuffices
def effective (sprinkled evening : Bool) := sprinkled && evening

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context20bp12.drop 12).take 2 = ["רבא", "אמר"]) else
  if p = «rabbah-b-rav-huna» then decide ((context20bp12.drop 22).take 5 = ["רבה", "בר", "רב", "הונא", "אמר"]) else
  false

theorem lostMeat (edible : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (context20bp13.drop 4).take 4 = ["נטמא", "בשר", "או", "שאבד"] ∧
     (words.drop 1).take 5 = ["כבשי", "עצרת", "ששחטן", "שלא", "לשמן"] ∧
     (words.drop 14).take 4 = ["הדם", "יזרק", "והבשר", "יאכל"]) ∧
    (permit false edible ≠ permit true edible ↔ edible = false) := by
  refine ⟨by decide, ?_⟩
  cases edible <;> decide

theorem afterward (did : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (context21ap1.drop 0).take 6 = ["הורצה", "על", "מנת", "להקטיר", "אימורין", "לערב"] ∧
     (context21ap1.drop 24).take 5 = ["שאני", "שבות", "שבת", "משבות", "י\"ט:"] ∧
     (words.drop 18).take 7 = ["ואם", "היתה", "שבת", "לא", "יזרוק", "ואם", "זרק"]) ∧
    (effective did true ≠ permit false false ↔ did = true) := by
  refine ⟨by decide, ?_⟩
  cases did <;> decide

end Talmud.FestivalLambsAndEveningBurning
