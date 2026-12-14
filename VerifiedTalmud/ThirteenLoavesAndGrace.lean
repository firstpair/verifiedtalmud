import VerifiedTalmud.Catalog
/-! 42a:1–2. The words close the explanation of why wine is not exempted by bread. The first flag marks such a drink; the second marks that it is taken during the meal. Rav Huna ate thirteen such loaves, three to a kav, without blessing. Rav Naḥman answered that whatever others make a meal of requires the blessing. Plain Rav Naḥman is taken as Rav Naḥman bar Yaakov. -/
namespace Talmud.ThirteenLoavesAndGrace
open Catalog

def paragraph1 : List String := ["דגורם", "ברכה", "לעצמו"]
def paragraph2 : List String := ["רב", "הונא", "אכל", "תליסר", "ריפתי", "בני", "תלתא", "תלתא", "בקבא", "ולא", "בריך", "א\"ל", "רב", "נחמן", "עדי", "כפנא", "אלא", "כל", "שאחרים", "קובעים", "עליו", "סעודה", "צריך", "לברך"]

def words : List String := paragraph1 ++ paragraph2
abbrev breadExempts (causesOwnBlessing duringMeal : Bool) := duringMeal && !causesOwnBlessing
abbrev mustBless (dessertBread othersFixMeal : Bool) := !dessertBread || othersFixMeal

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["רב", "הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 15).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 3 = ["דגורם", "ברכה", "לעצמו"]) ∧
    (breadExempts true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 6 = ["תליסר", "ריפתי", "בני", "תלתא", "תלתא", "בקבא"] ∧
     (words.drop 20).take 7 = ["כל", "שאחרים", "קובעים", "עליו", "סעודה", "צריך", "לברך"]) ∧
    (mustBless true o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ThirteenLoavesAndGrace
