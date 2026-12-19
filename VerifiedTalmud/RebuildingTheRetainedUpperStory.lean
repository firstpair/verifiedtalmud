import VerifiedTalmud.Catalog
/-! 64a:3. In Ravina’s proof to Rav Ashi from Reish Lakish, compare only present retention. If the sale already leaves the height to the seller, the condition adds nothing on that test. Apply the reply to Rav Pappa’s reading. Even assuming that the height ordinarily stays with the seller, the condition can determine whether the upper story may be rebuilt. -/
namespace Talmud.RebuildingTheRetainedUpperStory
open Catalog

def words : List String := ["ואי", "ס\"ד", "בסתמא", "לא", "קני", "למה", "לי", "על", "מנת", "אהני", "ליה", "על", "מנת", "דאי", "נפיל", "הדר", "בני", "לה:"]

def context64ap2 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "תא", "שמע", "דאמר", "ריש", "לקיש", "זאת", "אומרת", "המוכר", "בית", "לחבירו", "ואמר", "לו", "על", "מנת", "שדיוטא", "העליונה", "שלי", "דיוטא", "העליונה", "שלו", "ואמרינן", "למאי", "הלכתא", "רב", "זביד", "אמר", "שאם", "רצה", "להוציא", "בה", "זיזין", "מוציא", "רב", "פפא", "אמר", "שאם", "רצה", "לבנות", "עלייה", "על", "גבה", "בונה"]
def mayUse (soldHeight stipulation fallen : Bool) :=
  stipulation || (!soldHeight && !fallen)
def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context64ap2.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((context64ap2.drop 2).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context64ap2.drop 6).take 3 = ["דאמר", "ריש", "לקיש"]) else
  if p = «rav-pappa» then decide ((context64ap2.drop 36).take 10 = ["רב", "פפא", "אמר", "שאם", "רצה", "לבנות", "עלייה", "על", "גבה", "בונה"]) else
  false

theorem textualCase (sold : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 9 = ["ואי", "ס\"ד", "בסתמא", "לא", "קני", "למה", "לי", "על", "מנת"]) ∧
    (((context64ap2.drop 16).take 5 = ["על", "מנת", "שדיוטא", "העליונה", "שלי"]) ∧ (mayUse sold false false = mayUse sold true false ↔ sold = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases sold <;> decide

theorem consequence (fallen : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 9 = ["אהני", "ליה", "על", "מנת", "דאי", "נפיל", "הדר", "בני", "לה:"]) ∧
    (((context64ap2.drop 16).take 5 = ["על", "מנת", "שדיוטא", "העליונה", "שלי"]) ∧ (mayUse false false fallen ≠ mayUse false true fallen ↔ fallen = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases fallen <;> decide

end Talmud.RebuildingTheRetainedUpperStory
