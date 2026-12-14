import VerifiedTalmud.Catalog
/-! 20b:13–15. The numbers are months, as each view is stated in the teaching. The second name is abbreviated in the text and identified by his father and town. Let a, b and c be the periods of the three views in months. -/
namespace Talmud.MeritSuspendsThreeNineTwelve
open Catalog

def paragraph13 : List String := ["יש", "לה", "זכות", "היתה", "וכו'", "מני", "מתני'", "לא", "אבא", "יוסי", "בן", "חנן", "ולא", "ר\"א", "בן", "יצחק", "איש", "כפר", "דרום", "ולא", "רבי", "ישמעאל"]
def paragraph14 : List String := ["דתניא", "אם", "יש", "לה", "זכות", "תולה", "לה", "שלשה", "חדשים", "כדי", "הכרת", "העובר", "דברי", "אבא", "יוסי", "בן", "חנן", "ר\"א", "בן", "יצחק", "איש", "כפר", "דרום", "אומר", "ט'", "חדשים", "שנאמר", "(במדבר", "ה,", "כח)", "ונקתה", "ונזרעה", "זרע", "ולהלן", "הוא", "אומר", "(תהלים", "כב,", "לא)", "זרע", "יעבדנו", "יסופר", "זרע", "הראוי", "לספר"]
def paragraph15 : List String := ["רבי", "ישמעאל", "אומר", "שנים", "עשר", "חדש", "ואע\"פ", "שאין", "ראיה", "לדבר", "זכר", "לדבר", "דכתיב", "(דניאל", "ד,", "כד)", "להן", "מלכא", "מלכי", "ישפר", "עליך", "וחטיך", "בצדקה", "פרוק", "ועויתך", "במיחן", "ענין"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev months (p : Person) : Option Nat := if p = «abba-yosei-b-hanan» then some 3 else if p = «rabbi-elazar-b-yitzhak-of-kefar-darom» then some 9 else if p = «rabbi-yishmael-b-elisha» then some 12 else none

def inPassage (p : Person) : Bool :=
  if p = «abba-yosei-b-hanan» then decide ((words.drop 8).take 4 = ["אבא", "יוסי", "בן", "חנן"]) else
  if p = «rabbi-elazar-b-yitzhak-of-kefar-darom» then decide ((words.drop 14).take 5 = ["בן", "יצחק", "איש", "כפר", "דרום"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 20).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «abba-yosei-b-hanan» = true ∧
     inPassage «rabbi-elazar-b-yitzhak-of-kefar-darom» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 27).take 4 = ["תולה", "לה", "שלשה", "חדשים"]) ∧
    (months «abba-yosei-b-hanan» = some 3 ∧ months «rabbi-elazar-b-yitzhak-of-kefar-darom» = some 9 ∧ months «rabbi-yishmael-b-elisha» = some 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    (inPassage «abba-yosei-b-hanan» = true ∧
     inPassage «rabbi-elazar-b-yitzhak-of-kefar-darom» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 70).take 3 = ["שנים", "עשר", "חדש"]) ∧
    (a = 3 → b = 9 → c = 12 → a < b ∧ b < c ∧ a + b = c) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MeritSuspendsThreeNineTwelve
