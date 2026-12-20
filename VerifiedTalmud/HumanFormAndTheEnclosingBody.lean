import VerifiedTalmud.Catalog
/-! 71a:13, 71a:22, 71a:23–24. Model only the added necessary condition in the Rabbis’ reply for the ritual classification under discussion. Keep the preceding criteria fixed. Sufficiency of form alone remains outside the comparison. In the answer to the objection under bar Padda’s threshold, distinguish the two observers by knowledge alone. Evidence from one who witnessed the event can differ from the unknowing case exactly when the underlying fitness condition remains. Under Rabba’s argument the human body already contains an impure source. The sealed earthenware analogy seeks protection of a pure item against external impurity. An outward barrier by itself cannot supply both directions. -/
namespace Talmud.HumanFormAndTheEnclosingBody
open Catalog

def paragraph13 : List String := ["וחכמים", "אומרים", "כל", "שאינו", "מצורת", "אדם", "אינו", "ולד"]
def paragraph22 : List String := ["נהי", "דלא", "חזיא", "בפניו", "שלא", "בפניו", "מיחזיא", "חזיא", "ליה"]
def paragraph23 : List String := ["אשכחן", "טומאה", "בלועה", "טהרה", "בלועה", "מנלן"]
def paragraph24 : List String := ["קל", "וחומר", "ומה", "כלי", "חרס", "המוקף", "צמיד", "פתיל", "שאינו", "מציל", "על", "טומאה", "שבתוכו", "מלטמא", "דאמר", "מר", "טומאה", "רצוצה", "בוקעת", "ועולה", "עד", "לרקיע", "מציל", "על", "טהרה", "שבתוכו", "מלטמא"]
def context71ap12 : List String := ["דברי", "רבי", "מאיר"]
def context71ap21 : List String := ["אלא", "לבר", "פדא", "דאמר", "טומאה", "חמורה", "לגר", "וטומאה", "קלה", "עד", "לכלב", "משום", "דלא", "חזיא", "לגר", "הוא"]
def context71ap17 : List String := ["גמ׳", "אמר", "רבה", "כשם", "שטומאה", "בלועה", "אינה", "מטמאה", "כך", "טהרה", "בלועה", "אינה", "מיטמאה"]
def context71ap9 : List String := ["בהמה", "טהורה", "בכלל", "חיה", "טהורה", "ליצירה", "דתנן", "המפלת", "מין", "בהמה", "חיה", "ועוף", "בין", "טמאין", "בין", "טהורין", "אם", "זכר", "תשב", "לזכר"]
def context71bp1 : List String := ["אדם", "שמציל", "על", "טומאה", "שבתוכו", "מלטמא", "אינו", "דין", "שמציל", "על", "טהרה", "שבתוכו", "מליטמא"]
def words : List String := paragraph13 ++ paragraph22 ++ paragraph23 ++ paragraph24

def regarded (listed form sages : Bool) := listed && (!sages || form)
def usable (intrinsic observed : Bool) := intrinsic && !observed
def protectedBoth (outward inward : Bool) := outward && inward

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context71ap12.drop 1).take 2 = ["רבי", "מאיר"]) else
  if p = «bar-padda» then decide ((context71ap21.drop 2).take 1 = ["פדא"]) else
  if p = «rabbah-b-nachmani» then decide ((context71ap17.drop 1).take 2 = ["אמר", "רבה"]) else
  false

theorem necessaryForm (listed form : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (context71ap9.drop 7).take 5 = ["המפלת", "מין", "בהמה", "חיה", "ועוף"] ∧
     (words.drop 2).take 6 = ["כל", "שאינו", "מצורת", "אדם", "אינו", "ולד"]) ∧
    (regarded listed form false ≠ regarded listed form true ↔ listed = true ∧ form = false) := by
  refine ⟨by decide, ?_⟩
  cases listed <;> cases form <;> decide

theorem observer (possible : Bool) :
    (inPassage «bar-padda» = true ∧
     (words.drop 8).take 9 = ["נהי", "דלא", "חזיא", "בפניו", "שלא", "בפניו", "מיחזיא", "חזיא", "ליה"]) ∧
    (usable possible true ≠ usable possible false ↔ possible = true) := by
  refine ⟨by decide, ?_⟩
  cases possible <;> decide

theorem direction (inward : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (context71bp1.drop 0).take 6 = ["אדם", "שמציל", "על", "טומאה", "שבתוכו", "מלטמא"] ∧
     (words.drop 20).take 3 = ["טהרה", "בלועה", "מנלן"] ∧
     (words.drop 26).take 5 = ["כלי", "חרס", "המוקף", "צמיד", "פתיל"]) ∧
    ((protectedBoth true inward = true ↔ inward = true) ∧ protectedBoth false true = false) := by
  refine ⟨by decide, ?_⟩
  cases inward <;> decide

end Talmud.HumanFormAndTheEnclosingBody
