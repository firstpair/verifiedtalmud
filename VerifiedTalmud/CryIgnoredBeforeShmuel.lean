import VerifiedTalmud.Catalog
/-! 55a:2–3. Shmuel heard the woman but points to Mar Ukva, who sits at the head of the court. The heavier charge falls on the one who both hears and holds the court. The verse addressed to the house of David asks two things: judgment in the morning and rescue of the robbed. -/
namespace Talmud.CryIgnoredBeforeShmuel
open Catalog

def paragraph2 : List String := ["רב", "יהודה", "הוה", "יתיב", "קמיה", "דשמואל", "אתאי", "ההיא", "איתתא", "קא", "צווחה", "קמיה", "ולא", "הוה", "משגח", "בה", "א\"ל", "לא", "סבר", "ליה", "מר", "(משלי", "כא,", "יג)", "אוטם", "אזנו", "מזעקת", "דל", "גם", "הוא", "יקרא", "ולא", "יענה", "א\"ל", "שיננא", "רישך", "בקרירי", "רישא", "דרישיך", "בחמימי", "הא", "יתיב", "מר", "עוקבא", "אב", "ב\"ד"]
def paragraph3 : List String := ["דכתיב", "(ירמיהו", "כא,", "יב)", "בית", "דוד", "כה", "אמר", "ה'", "דינו", "לבקר", "משפט", "והצילו", "גזול", "מיד", "עושק", "פן", "תצא", "כאש", "חמתי", "ובערה", "ואין", "מכבה", "מפני", "רוע", "מעלליהם", "וגו'"]

def words : List String := paragraph2 ++ paragraph3
abbrev answerable (heardTheCry headsTheCourt : Bool) := heardTheCry && headsTheCourt
abbrev wrathGoesOut (judgedInTheMorning rescuedTheRobbed : Bool) := !(judgedInTheMorning && rescuedTheRobbed)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 4 = ["רב", "יהודה", "הוה", "יתיב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 2 = ["קמיה", "דשמואל"]) else
  if p = «mar-ukva» then decide ((words.drop 42).take 2 = ["מר", "עוקבא"]) else
  false

theorem textualCase (h c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 35).take 5 = ["רישך", "בקרירי", "רישא", "דרישיך", "בחמימי"]) ∧
    (answerable h c = true ↔ h = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

theorem consequence (j r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 55).take 7 = ["דינו", "לבקר", "משפט", "והצילו", "גזול", "מיד", "עושק"]) ∧
    (wrathGoesOut j r = false ↔ j = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases r <;> decide

end Talmud.CryIgnoredBeforeShmuel
