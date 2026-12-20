import VerifiedTalmud.Catalog
/-! 23a:7, 23a:8. The possibility raised for Rabbi Eliezer relies on the disqualifying load described by Rav Yehuda in Rav’s name. With ordinary monetary incentives assumed, a larger loss outweighs the small convenience. Treat the text’s proposed overpowering impulse as a hypothesis disabling the monetary argument. This tests the reasoning without assigning behavior to a population. -/
namespace Talmud.SmallGainAndLargeLoss
open Catalog

def paragraph7 : List String := ["מר", "סבר", "חיישינן", "ומר", "סבר", "לא", "חיישינן", "לא", "ס\"ד", "משום", "ניחא", "פורתא", "לא", "מפסיד", "טובא"]
def paragraph8 : List String := ["ה\"נ", "לימא", "משום", "הנאה", "פורתא", "לא", "מפסיד", "טובא", "התם", "יצרו", "תוקפו"]
def context23ap5 : List String := ["רבי", "פדת", "אמר", "לא", "קשיא", "הא", "רבי", "אליעזר", "הא", "רבנן", "דתנן", "גבי", "פרת", "חטאת", "ר'", "אליעזר", "אומר", "אינה", "נקחת", "מן", "העובדי", "כוכבים", "וחכמים", "מתירין", "מאי", "לאו", "בהא", "קמיפלגי", "דר\"א", "סבר", "חיישינן", "לרביעה", "ורבנן", "סברי", "לא", "חיישינן", "לרביעה"]
def context23ap6 : List String := ["ממאי", "דלמא", "דכ\"ע", "לא", "חיישינן", "לרביעה", "והכא", "היינו", "טעמא", "דרבי", "אליעזר", "כדרב", "יהודה", "אמר", "רב", "דאמר", "רב", "יהודה", "אמר", "רב", "הניח", "עליהן", "עודה", "של", "שקין", "פסלה", "ובעגלה", "עד", "שתמשוך", "בה"]
def words : List String := paragraph7 ++ paragraph8

def deterred (overcome : Bool) (gain loss : Nat) := !overcome && decide (gain < loss)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pedat» then decide ((context23ap5.drop 0).take 2 = ["רבי", "פדת"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context23ap5.drop 6).take 2 = ["רבי", "אליעזר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context23ap6.drop 16).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((context23ap6.drop 18).take 3 = ["אמר", "רב", "הניח"]) else
  false

theorem work (gain loss : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["מר", "סבר", "חיישינן", "ומר", "סבר", "לא", "חיישינן"] ∧
     (words.drop 9).take 6 = ["משום", "ניחא", "פורתא", "לא", "מפסיד", "טובא"]) ∧
    (deterred false gain loss = true ↔ gain < loss) := by
  refine ⟨by decide, ?_⟩
  simp [deterred]

theorem objection (gain loss : Nat) :
    (inPassage «rabbi-pedat» = true ∧
     (words.drop 15).take 5 = ["ה\"נ", "לימא", "משום", "הנאה", "פורתא"] ∧
     (words.drop 23).take 3 = ["התם", "יצרו", "תוקפו"]) ∧
    (gain < loss → deterred false gain loss ≠ deterred true gain loss) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [deterred,h]

end Talmud.SmallGainAndLargeLoss
