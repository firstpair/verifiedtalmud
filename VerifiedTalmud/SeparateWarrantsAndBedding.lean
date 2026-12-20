import VerifiedTalmud.Catalog
/-! 32b:11–12, 32b:13, 32b:14, 32b:15–16. Following the discussion of age and textual support, use the counting of sightings like days as the first differentiating feature. Test the need for the second text under this objection. Here the suggested distinction is an involuntary occurrence. Compare whether the separate objections based on number and on cause block the respective analogies. Number layers from one through ten. In the rejected pressure-only reading every layer bears the load, so the tenth is not selected uniquely by that property. Follow the reading that the zav is beneath the object. Apply the same outgoing rule to the other bedding in the comparison. Among these targets exactly food and liquid can receive impurity from it. -/
namespace Talmud.SeparateWarrantsAndBedding
open Catalog

def paragraph11 : List String := ["למה", "לי", "למכתב", "בזכרים", "ולמה", "לי", "למכתב", "בנקבות"]
def paragraph12 : List String := ["צריכי", "דאי", "כתב", "רחמנא", "בזכרים", "משום", "דמטמאו", "בראיות", "כבימים", "אבל", "נקבות", "דלא", "מטמאו", "בראיות", "כבימים", "אימא", "לא"]
def paragraph13 : List String := ["ואי", "כתב", "רחמנא", "בנקבות", "משום", "דקמטמו", "באונס", "אבל", "זכרים", "דלא", "מטמאו", "באונס", "אימא", "לא", "צריכא"]
def paragraph14 : List String := ["הכותים", "מטמאין", "משכב", "תחתון", "כעליון", "מאי", "משכב", "תחתון", "כעליון", "אילימא", "דאי", "איכא", "י'", "מצעות", "ויתיב", "עלייהו", "מטמו", "להו", "פשיטא", "דהא", "דרס", "להו"]
def paragraph15 : List String := ["אלא", "שיהא", "תחתונו", "של", "בועל", "נדה", "כעליונו", "של", "זב", "מה", "עליונו", "של", "זב", "אינו", "מטמא", "אלא", "אוכלין", "ומשקין", "אף", "תחתונו", "של", "בועל", "נדה", "אינו", "מטמא", "אלא", "אוכלין", "ומשקין"]
def paragraph16 : List String := ["עליונו", "של", "זב", "מנלן", "דכתיב", "(ויקרא", "טו,", "י)", "וכל", "הנוגע", "בכל", "אשר", "יהיה", "תחתיו", "יטמא", "מאי", "תחתיו"]
def context32bp7 : List String := ["רבי", "ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקה", "אומר", "אין", "צריך", "הרי", "הוא", "אומר", "(ויקרא", "טו,", "לג)", "לזכר", "ולנקבה", "לזכר", "כל", "שהוא", "זכר", "בין", "שהוא", "גדול", "בין", "שהוא", "קטן", "ולנקבה", "כל", "שהיא", "נקבה", "בין", "גדולה", "בין", "קטנה", "א\"כ", "מה", "ת\"ל", "איש", "איש", "דברה", "תורה", "כלשון", "בני", "אדם"]
def context32bp9 : List String := ["אמר", "רבא", "הלכתא", "נינהו", "ואסמכינהו", "רבנן", "אקראי", "הי", "הלכתא", "והי", "קרא", "אילימא", "בן", "יום", "אחד", "הלכתא", "ובן", "ט'", "שנים", "ויום", "אחד", "קרא", "קרא", "סתמא", "כתיב"]
def context33ap1 : List String := ["אילימא", "תחתיו", "דזב", "(ויקרא", "ט״ו:י׳", ")", "מואיש", "אשר", "יגע", "במשכבו", "נפקא", "אלא", "הנוגע", "בכל", "אשר", "יהיה", "הזב", "תחתיו", "ומאי", "ניהו", "עליון", "של", "זב"]
def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16

inductive Target where
  | food | drink | person | utensil
  deriving DecidableEq
def bounded (explicitRule exceptional : Bool) := explicitRule || !exceptional
def passes : Target → Bool
  | .food | .drink => true
  | _ => false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((context32bp7.drop 0).take 4 = ["רבי", "ישמעאל", "בנו", "של"]) else
  if p = «rava» then decide ((context32bp9.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem sightings (d : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["למה", "לי", "למכתב", "בזכרים", "ולמה", "לי", "למכתב", "בנקבות"] ∧
     (words.drop 13).take 4 = ["משום", "דמטמאו", "בראיות", "כבימים"]) ∧
    (bounded true d ≠ bounded false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem compulsion (a b : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 29).take 3 = ["משום", "דקמטמו", "באונס"] ∧
     (words.drop 37).take 3 = ["אימא", "לא", "צריכא"]) ∧
    (bounded false a ≠ bounded false b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem layers (layer : Nat) :
    ((words.drop 50).take 8 = ["דאי", "איכא", "י'", "מצעות", "ויתיב", "עלייהו", "מטמו", "להו"]) ∧
    (1 ≤ layer → layer ≤ 10 → 10-layer < 10 ∧ (10-layer = 0 ↔ layer = 10)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem direction (t : Target) :
    ((context33ap1.drop 11).take 7 = ["אלא", "הנוגע", "בכל", "אשר", "יהיה", "הזב", "תחתיו"] ∧
     (words.drop 80).take 10 = ["אף", "תחתונו", "של", "בועל", "נדה", "אינו", "מטמא", "אלא", "אוכלין", "ומשקין"] ∧
     (words.drop 105).take 2 = ["מאי", "תחתיו"]) ∧
    (passes t = false ↔ t = .person ∨ t = .utensil) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SeparateWarrantsAndBedding
