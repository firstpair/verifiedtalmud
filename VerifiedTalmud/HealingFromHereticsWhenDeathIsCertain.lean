import VerifiedTalmud.Catalog
/-! 27b:2–4. Prognoses are numbered: 0 will live, 1 may live or die, 2 will certainly die; the flag says the healer is a heretic. Rava, or Rav Ḥisda, reports that only one certain to die may be healed by them. The first flag says the course of action risks only a short life, the second that it may gain lasting life. The lepers at Samaria (II Kings 7:4) risked their short life for the chance of living, so short life is not weighed. -/
namespace Talmud.HealingFromHereticsWhenDeathIsCertain
open Catalog

def paragraph2 : List String := ["אמר", "רבא", "א\"ר", "יוחנן", "ואמרי", "לה", "אמר", "רב", "חסדא", "אמר", "ר'", "יוחנן", "ספק", "חי", "ספק", "מת", "אין", "מתרפאין", "מהן", "ודאי", "מת", "מתרפאין", "מהן"]
def paragraph3 : List String := ["מת", "האיכא", "חיי", "שעה", "לחיי", "שעה", "לא", "חיישינן"]
def paragraph4 : List String := ["ומנא", "תימרא", "דלחיי", "שעה", "לא", "חיישינן", "דכתיב", "(מלכים", "ב", "ז,", "ד)", "אם", "אמרנו", "נבוא", "העיר", "והרעב", "בעיר", "ומתנו", "שם", "והאיכא", "חיי", "שעה", "אלא", "לאו", "לחיי", "שעה", "לא", "חיישינן"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mayAccept (prognosis : Nat) (fromHeretic : Bool) : Bool := !fromHeretic || prognosis = 2
abbrev weighs (temporaryLife longLife : Bool) : Bool := longLife

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rav-chisda» then decide ((words.drop 6).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 12).take 11 = ["ספק", "חי", "ספק", "מת", "אין", "מתרפאין", "מהן", "ודאי", "מת", "מתרפאין", "מהן"]) ∧
    (mayAccept 1 true = false ∧ mayAccept 2 true = true ∧ mayAccept 1 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 31).take 6 = ["ומנא", "תימרא", "דלחיי", "שעה", "לא", "חיישינן"]) ∧
    (weighs true false = false ∧ weighs false true = true ∧ weighs true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HealingFromHereticsWhenDeathIsCertain
