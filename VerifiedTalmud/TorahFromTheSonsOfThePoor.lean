import VerifiedTalmud.Catalog
/-! 81a:2–3. One each for grime, for study in company and for the sons of the poor. Each flag marks one of the four answers, of Rav Yosef, Rav Sheshet son of Rav Idi, Mar Zutra and Rav Ashi. -/
namespace Talmud.TorahFromTheSonsOfThePoor
open Catalog

def paragraph2 : List String := ["שלחו", "מתם", "הזהרו", "בערבוביתא", "הזהרו", "בחבורה", "הזהרו", "בבני", "עניים", "שמהן", "תצא", "תורה", "שנאמר", "(במדבר", "כד,", "ז)", "יזל", "מים", "מדליו", "שמהן", "תצא", "תורה"]
def paragraph3 : List String := ["ומפני", "מה", "אין", "מצויין", "ת\"ח", "לצאת", "ת\"ח", "מבניהן", "אמר", "רב", "יוסף", "שלא", "יאמרו", "תורה", "ירושה", "היא", "להם", "רב", "ששת", "בריה", "דרב", "אידי", "אומר", "כדי", "שלא", "יתגדרו", "על", "הצבור", "מר", "זוטרא", "אומר", "מפני", "שהן", "מתגברין", "על", "הצבור", "רב", "אשי", "אומר", "משום", "דקרו", "לאינשי", "חמרי"]

def words : List String := paragraph2 ++ paragraph3
abbrev reasons (yosef sheshet zutra ashi : Bool) : Nat := yosef.toNat + sheshet.toNat + zutra.toNat + ashi.toNat

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 30).take 4 = ["אמר", "רב", "יוסף", "שלא"]) else
  if p = «rav-sheshet-b-rav-idi» then decide ((words.drop 39).take 6 = ["רב", "ששת", "בריה", "דרב", "אידי", "אומר"]) else
  if p = «mar-zutra» then decide ((words.drop 50).take 3 = ["מר", "זוטרא", "אומר"]) else
  if p = «rav-ashi» then decide ((words.drop 58).take 4 = ["רב", "אשי", "אומר", "משום"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-sheshet-b-rav-idi» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 2).take 10 = ["הזהרו", "בערבוביתא", "הזהרו", "בחבורה", "הזהרו", "בבני", "עניים", "שמהן", "תצא", "תורה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-sheshet-b-rav-idi» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 33).take 6 = ["שלא", "יאמרו", "תורה", "ירושה", "היא", "להם"] ∧
     (words.drop 61).take 4 = ["משום", "דקרו", "לאינשי", "חמרי"]) ∧
    (reasons true true true true = 4 ∧ reasons true false false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TorahFromTheSonsOfThePoor
