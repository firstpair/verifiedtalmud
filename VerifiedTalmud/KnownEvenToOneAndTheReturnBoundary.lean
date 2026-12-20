import VerifiedTalmud.Catalog
/-! 81b:10, 81b:23. One knower anywhere suffices. Test the proposed pair suggested by Rabbi Yoḥanan and the wider public reading of Reish Lakish with any threshold of at least two. This explains treating the text as support for the tradition. Use Rav Ḥama bar Ukva’s distinction between traveler and resident for the small remainder. The traveler short of the boundary returns. Leave aside those voluntarily using the public wood. -/
namespace Talmud.KnownEvenToOneAndTheReturnBoundary
open Catalog

def paragraph10 : List String := ["אלא", "טומאת", "התהום", "הלכתא", "גמירי", "לה", "וקרא", "אסמכתא", "בעלמא"]
def paragraph23 : List String := ["נטמא", "מיעוטו", "וכו'", "ורמינהו", "וכן", "מי", "שיצא", "מירושלים", "ונזכר", "שיש", "בידו", "בשר", "קדש", "אם", "עבר", "צופים", "שורפו", "במקומו", "ואם", "לאו"]
def context81bp8 : List String := ["לר'", "יוחנן", "דאמר", "לכם", "במחוורת", "לכם", "עד", "דידעי", "בה", "תרין"]
def context81bp9 : List String := ["לרשב\"ל", "דאמר", "כדרך", "עד", "דידעי", "כולי", "עלמא"]
def context81bp7 : List String := ["מיתיבי", "אי", "זהו", "טומאת", "התהום", "כל", "שלא", "הכיר", "בה", "אחד", "בסוף", "העולם", "הכיר", "בה", "אחד", "בסוף", "העולם", "אין", "זה", "טומאת", "התהום", "לר\"א", "דאמר", "במחוורת", "עליו", "עד", "דידע", "הוא"]
def context81bp21 : List String := ["מתני׳", "נטמא", "שלם", "או", "רובו", "שורפין", "אותו", "לפני", "הבירה", "מעצי", "המערכה", "נטמא", "מיעוטו", "והנותר", "שורפין", "אותו", "בחצרותיהן", "או", "על", "גגותיהן", "מעצי", "עצמן", "הציקנין", "שורפין", "אותו", "לפני", "הבירה", "בשביל", "ליהנות", "מעצי", "המערכה:"]
def context82ap1 : List String := ["חוזר", "ושורפו", "לפני", "הבירה", "מעצי", "המערכה"]
def context82ap2 : List String := ["רב", "חמא", "בר", "עוקבא", "לא", "קשיא", "כאן", "באכסנאי", "כאן", "בבעל", "הבית"]
def words : List String := paragraph10 ++ paragraph23

def hidden (knowers need : Nat) := decide (knowers < need)
def returnToTemple (traveler passed : Bool) := traveler && !passed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context81bp8.drop 1).take 2 = ["יוחנן", "דאמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context81bp9.drop 0).take 1 = ["לרשב\"ל"]) else
  if p = «rebbi-hamai-b-uqba» then decide ((context82ap2.drop 0).take 4 = ["רב", "חמא", "בר", "עוקבא"]) else
  false

theorem oneWitness (publicSize : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context81bp7.drop 12).take 9 = ["הכיר", "בה", "אחד", "בסוף", "העולם", "אין", "זה", "טומאת", "התהום"] ∧
     (words.drop 1).take 8 = ["טומאת", "התהום", "הלכתא", "גמירי", "לה", "וקרא", "אסמכתא", "בעלמא"]) ∧
    (2 ≤ publicSize → hidden 1 1 = false ∧ hidden 1 2 = true ∧ hidden 1 publicSize = true) := by
  refine ⟨by decide, ?_⟩
  simp [hidden] <;> omega

theorem crossing (t p : Bool) :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     (context81bp21.drop 11).take 6 = ["נטמא", "מיעוטו", "והנותר", "שורפין", "אותו", "בחצרותיהן"] ∧
     (context82ap1.drop 0).take 6 = ["חוזר", "ושורפו", "לפני", "הבירה", "מעצי", "המערכה"] ∧
     (words.drop 22).take 7 = ["אם", "עבר", "צופים", "שורפו", "במקומו", "ואם", "לאו"]) ∧
    (returnToTemple t p ≠ returnToTemple t true ↔ t = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

end Talmud.KnownEvenToOneAndTheReturnBoundary
