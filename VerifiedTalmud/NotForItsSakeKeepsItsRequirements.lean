import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 89b:15–16. The flags mark slaughter not for its own sake and Rabbi Yoḥanan’s principle that the offering keeps its requirements, for otherwise one would disqualify it. It still needs libations; slaughtered for its own sake it needs them in any case. The flags mark slaughter not for its own sake and extending Rabbi Yoḥanan’s principle; the number is the tenths of flour in the lamb’s meal offering. If the principle holds, the omer lamb slaughtered not for its own sake should still have its doubled meal offering of two tenths; without the principle it would get the ordinary one. -/
namespace Talmud.NotForItsSakeKeepsItsRequirements
open Catalog

def paragraph15 : List String := ["אמר", "ר'", "יוחנן", "אשם", "מצורע", "ששחטו", "שלא", "לשמו", "טעון", "נסכים", "שאם", "אי", "אתה", "אומר", "כן", "פסלתו"]
def paragraph16 : List String := ["מתקיף", "לה", "רב", "מנשיא", "בר", "גדא", "אלא", "מעתה", "כבש", "הבא", "עם", "העומר", "ששחטו", "שלא", "לשמו", "תהא", "מנחתו", "כפולה", "שאם", "אי", "אתה", "אומר", "כן", "פסלתו"]

def words : List String := paragraph15 ++ paragraph16
abbrev needsLibations (notForItsSake rYohanansPrinciple : Bool) : Bool := !notForItsSake || rYohanansPrinciple
abbrev omerLambMealTenths (notForItsSake extendPrinciple : Bool) : Nat := if notForItsSake && !extendPrinciple then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 4 = ["אמר", "ר'", "יוחנן", "אשם"]) else
  if p = «rav-menashya-b-gada» then decide ((words.drop 16).take 6 = ["מתקיף", "לה", "רב", "מנשיא", "בר", "גדא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-menashya-b-gada» = true ∧
     (words.drop 3).take 7 = ["אשם", "מצורע", "ששחטו", "שלא", "לשמו", "טעון", "נסכים"]) ∧
    (needsLibations true true = true ∧ needsLibations false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-menashya-b-gada» = true ∧
     (words.drop 24).take 10 = ["כבש", "הבא", "עם", "העומר", "ששחטו", "שלא", "לשמו", "תהא", "מנחתו", "כפולה"]) ∧
    (omerLambMealTenths true true = 2 ∧ omerLambMealTenths true false = 1 ∧ omerLambMealTenths false false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotForItsSakeKeepsItsRequirements
