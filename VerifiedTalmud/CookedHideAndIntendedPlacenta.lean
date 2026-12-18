import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 77b:2–3. The first flag says the part is the hide (otherwise the placenta), the second that it was cooked, the third that one intended to eat it. Hide needs cooking and the placenta needs intention. The first flag says the part is flesh, the second that it is one of the five excluded parts: hide, bones, sinews, horns and hooves. An excluded part never imparts carcass impurity. -/
namespace Talmud.CookedHideAndIntendedPlacenta
open Catalog

def paragraph2 : List String := ["טומאת", "אוכלין", "דתניא", "העור", "והשליא", "אין", "מטמאין", "טומאת", "אוכלין", "עור", "ששלקו", "והשליא", "שחישב", "עליה", "מטמאין", "טומאת", "אוכלין"]
def paragraph3 : List String := ["טומאת", "נבילות", "נמי", "תנינא", "(ויקרא", "יא,", "לט)", "בנבלתה", "ולא", "בעור", "ולא", "בעצמות", "ולא", "בגידין", "ולא", "בקרנים", "ולא", "בטלפים"]

def words : List String := paragraph2 ++ paragraph3
abbrev foodImpure (isHide cooked intended : Bool) : Bool := if isHide then cooked else intended
abbrev carcassDefiles (isFlesh excludedPart : Bool) : Bool := isFlesh && !excludedPart

def attribution4 : List String := ["ואמר", "רבה", "בר", "רב", "חנא", "לא", "נצרכה", "אלא", "שעשאן", "ציקי", "קדרה"]

def participant (p : Person) : Bool :=
  if p = «rabba-b-rav-hana» then decide ((attribution4.drop 1).take 4 = ["רבה", "בר", "רב", "חנא"]) else
  false

theorem textualCase (c i : Bool) :
    ((words.drop 9).take 8 = ["עור", "ששלקו", "והשליא", "שחישב", "עליה", "מטמאין", "טומאת", "אוכלין"]) ∧
    (foodImpure true c i = c ∧ foodImpure false c i = i) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

theorem consequence (f e : Bool) :
    (participant «rabba-b-rav-hana» = true) ∧
    (((words.drop 25).take 10 = ["ולא", "בעור", "ולא", "בעצמות", "ולא", "בגידין", "ולא", "בקרנים", "ולא", "בטלפים"]) ∧
    (carcassDefiles f true = false ∧ carcassDefiles true e = !e)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> cases e <;> decide

end Talmud.CookedHideAndIntendedPlacenta
