import VerifiedTalmud.Catalog
/-! 59a:5, 59a:9. Encode the initial attributions to Rabbi Yoḥanan opposite Rabbi Yosei bar Ḥanina and Rabbi Elazar. Reversing either pair alone restores agreement. Requiring something like the original function singles out reversal in the bell report. Rabba bar bar Ḥana reports Rabbi Yoḥanan’s identification, illustrated by Rabbi Akiva’s gift. Encode the three subsequent rulings in order by liability, prohibition with exemption and prior permission. -/
namespace Talmud.ReversalsAndTheCityOfGold
open Catalog

def paragraph5 : List String := ["איפוך", "קמייתא", "ומאי", "חזית", "דאפכת", "קמייתא", "איפוך", "בתרייתא"]
def paragraph9 : List String := ["ולא", "בעיר", "של", "זהב:", "מאי", "בעיר", "של", "זהב", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "ירושלים", "דדהבא"]
def context59ap2 : List String := ["איתמר", "נמי", "אמר", "ר'", "יוסי", "בר'", "חנינא", "הואיל", "וראוי", "להקישו", "על", "גבי", "חרס", "ר'", "יוחנן", "אמר", "הואיל", "וראוי", "לגמע", "בו", "מים", "לתינוק"]
def context59ap4 : List String := ["ר'", "אלעזר", "אומר", "במדרסות", "אומרים", "עמוד", "ונעשה", "מלאכתנו", "ואין", "אומרים", "בטמא", "מת", "עמוד", "ונעשה", "מלאכתנו", "ור'", "יוחנן", "אמר", "אף", "אומר", "בטמא", "מת", "עמוד", "ונעשה", "מלאכתנו"]
def context59ap6 : List String := ["הא", "שמעינן", "ליה", "לרבי", "יוחנן", "דבעי", "מעין", "מלאכה", "ראשונה", "(.", "דתניא).", "סנדל", "של", "בהמה", "של", "מתכת", "טמא", "למאי", "חזי", "אמר", "רב", "ראוי", "לשתות", "בו", "מים", "במלחמה", "ור'", "חנינא", "אמר", "ראוי", "לסוך", "בו", "שמן", "במלחמה", "ור'", "יוחנן", "אמר", "בשעה", "שבורח", "מן", "הקרב", "מניחו", "ברגליו", "ורץ", "על", "קוצין", "ועל", "הברקנים"]
def context59bp1 : List String := ["כדעבד", "ליה", "רבי", "עקיבא", "לדביתהו"]
def context59bp2 : List String := ["ת\"ר", "לא", "תצא", "אשה", "בעיר", "של", "זהב", "ואם", "יצתה", "חייבת", "חטאת", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "לא", "תצא", "ואם", "יצתה", "פטורה", "רבי", "אליעזר", "אומר", "יוצאה", "אשה", "בעיר", "של", "זהב", "לכתחלה"]
def words : List String := paragraph5 ++ paragraph9

def agrees (reverseBell reverseSeat : Bool) := reverseBell == !reverseSeat
def resultFor (permitted liable : Bool) := if permitted then 0 else if liable then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((context59ap2.drop 2).take 5 = ["אמר", "ר'", "יוסי", "בר'", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context59ap2.drop 13).take 3 = ["ר'", "יוחנן", "אמר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context59ap4.drop 0).take 3 = ["ר'", "אלעזר", "אומר"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 16).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-akiva» then decide ((context59bp1.drop 2).take 3 = ["רבי", "עקיבא", "לדביתהו"]) else
  false

theorem whichReport (b s : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (context59ap6.drop 0).take 9 = ["הא", "שמעינן", "ליה", "לרבי", "יוחנן", "דבעי", "מעין", "מלאכה", "ראשונה"] ∧
     (words.drop 0).take 2 = ["איפוך", "קמייתא"] ∧
     (words.drop 6).take 2 = ["איפוך", "בתרייתא"]) ∧
    ((agrees b s = true ↔ b ≠ s) ∧ (agrees b s && b) = (b && !s)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem commonExample :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context59bp2.drop 11).take 10 = ["דברי", "רבי", "מאיר", "וחכמים", "אומרים", "לא", "תצא", "ואם", "יצתה", "פטורה"] ∧
     (context59bp2.drop 21).take 9 = ["רבי", "אליעזר", "אומר", "יוצאה", "אשה", "בעיר", "של", "זהב", "לכתחלה"] ∧
     (words.drop 12).take 12 = ["מאי", "בעיר", "של", "זהב", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "ירושלים", "דדהבא"]) ∧
    ([resultFor false true, resultFor false false, resultFor true false] = [2,1,0]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReversalsAndTheCityOfGold
