import VerifiedTalmud.Catalog
/-! 14b:20. The blessing “who creates many souls” after drinking; the flags mark drinking for thirst and his view. Go and see what the people do; custom decides. One blessing before, a second after under Rabbi Tarfon. -/
namespace Talmud.GoSeeWhatThePeopleDo
open Catalog

def words : List String := ["איכא", "דמתני", "לה", "אהא", "השותה", "מים", "לצמאו", "אומר", "שהכל", "נהיה", "בדברו", "ר'", "טרפון", "אומר", "בורא", "נפשות", "רבות", "וחסרונן", "על", "כל", "מה", "שבראת", "א\"ל", "רב", "חנן", "לאביי", "הלכתא", "מאי", "א\"ל", "פוק", "חזי", "מאי", "עמא", "דבר"]

abbrev blessingsFor (tarfonView : Bool) : Nat := if tarfonView then 2 else 1
abbrev recitesAfter (forThirst tarfonView : Bool) : Bool := forThirst && tarfonView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 11).take 2 = ["ר'", "טרפון"]) else
  if p = «rav-hanan» then decide ((words.drop 23).take 2 = ["רב", "חנן"]) else
  if p = «abaye» then decide ((words.drop 25).take 1 = ["לאביי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rav-hanan» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 4 = ["בורא", "נפשות", "רבות", "וחסרונן"]) ∧
    (recitesAfter true t = t ∧ recitesAfter false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rav-hanan» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 29).take 5 = ["פוק", "חזי", "מאי", "עמא", "דבר"]) ∧
    (blessingsFor true = 2 ∧ blessingsFor false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoSeeWhatThePeopleDo
