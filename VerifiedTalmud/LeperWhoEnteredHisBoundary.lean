import VerifiedTalmud.Catalog
/-! 67a:7–8. The flags mark entry within the forbidden boundary and the existence of a negative commandment for it. Rav Ḥisda says he is exempt from lashes; without a negative commandment there is no flogging however he entered. “He shall dwell alone; outside the camp shall his dwelling be”: the verse turned the prohibition into a positive command, so no negative commandment remains; had there been one, entry would bring lashes. -/
namespace Talmud.LeperWhoEnteredHisBoundary
open Catalog

def paragraph7 : List String := ["אמר", "רב", "חסדא", "מצורע", "שנכנס", "לפנים", "ממחיצתו", "פטור", "שנאמר", "(ויקרא", "יג,", "מו)", "בדד", "ישב", "מחוץ", "למחנה", "מושבו"]
def paragraph8 : List String := ["בדד", "ישב", "לבדו", "ישב", "מחוץ", "למחנה", "מושבו", "הכתוב", "נתקו", "לעשה"]

def words : List String := paragraph7 ++ paragraph8
abbrev lashed (enteredBoundary negativeCommandment : Bool) : Bool := enteredBoundary && negativeCommandment

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 5 = ["מצורע", "שנכנס", "לפנים", "ממחיצתו", "פטור"]) ∧
    (lashed true false = false ∧ lashed e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 24).take 3 = ["הכתוב", "נתקו", "לעשה"]) ∧
    (lashed true true = true ∧ lashed false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.LeperWhoEnteredHisBoundary
