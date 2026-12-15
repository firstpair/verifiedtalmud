import VerifiedTalmud.Catalog
/-! 102a:11–12. The first flag marks manure caught in the renter’s vessel, the second Rabbi Yose bar Ḥanina’s rule that a courtyard acquires for its owner. On that rule, manure caught from the air should be the landlord’s. The renter attached his vessel to the cow, so the manure never enters the courtyard’s air. -/
namespace Talmud.ManureFromAirOfTheCourtyard
open Catalog

def paragraph11 : List String := ["מיתיבי", "זבל", "היוצא", "מן", "התנור", "ומן", "הכירים", "והקולט", "מן", "האויר", "הרי", "הוא", "שלו", "ושברפת", "ושבחצר", "של", "בעל", "הבית", "ואם", "איתא", "להא", "דר'", "יוסי", "בר'", "חנינא", "דאמר", "חצרו", "של", "אדם", "קונה", "לו", "שלא", "מדעתו", "קולט", "מאויר", "אמאי", "הרי", "הוא", "שלו", "אויר", "חצרו", "הוא"]
def paragraph12 : List String := ["אמר", "אביי", "במדביק", "כלי", "בשולי", "פרה"]

def words : List String := paragraph11 ++ paragraph12
abbrev renters (caughtInVessel courtyardAcquires : Bool) : Bool := caughtInVessel || !courtyardAcquires

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 21).take 4 = ["דר'", "יוסי", "בר'", "חנינא"]) else
  if p = «abaye» then decide ((words.drop 42).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 33).take 9 = ["קולט", "מאויר", "אמאי", "הרי", "הוא", "שלו", "אויר", "חצרו", "הוא"]) ∧
    (renters false c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 44).take 4 = ["במדביק", "כלי", "בשולי", "פרה"]) ∧
    (renters true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ManureFromAirOfTheCourtyard
