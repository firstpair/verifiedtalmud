import VerifiedTalmud.Catalog
/-! 55b:2–3. The first flag marks that priests eat the offering, the second that Ulla’s reason, the priests’ distress, is followed; a sin-offering is eaten by priests, so on Ulla’s view the mishna names it. The first flag marks a burnt-offering, the second a sin-offering; the decree that the altar not be said to consume stolen goods covers the burnt-offering all the more, and even the sin-offering. -/
namespace Talmud.AltarConsumingStolenGoods
open Catalog

def paragraph2 : List String := ["בשלמא", "לעולא", "היינו", "דקתני", "חטאת", "אלא", "לרב", "יהודה", "מאי", "איריא", "חטאת", "אפי'", "עולה", "נמי"]
def paragraph3 : List String := ["לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "עולה", "דכליל", "היא", "אלא", "אפי'", "חטאת", "נמי", "דחלב", "ודם", "הוא", "דסליק", "לגבי", "מזבח", "ואידך", "כהנים", "אכלי", "ליה", "אפי'", "הכי", "גזור", "שלא", "יאמרו", "מזבח", "אוכל", "גזילות"]

def words : List String := paragraph2 ++ paragraph3
abbrev mentionsSinOffering (priestsEat followsUlla : Bool) := priestsEat && followsUlla
abbrev decreeApplies (burntOffering sinOffering : Bool) := burntOffering || sinOffering

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["בשלמא", "לעולא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 3 = ["אלא", "לרב", "יהודה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 5 = ["בשלמא", "לעולא", "היינו", "דקתני", "חטאת"]) ∧
    (mentionsSinOffering true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 17).take 9 = ["לא", "מיבעיא", "עולה", "דכליל", "היא", "אלא", "אפי'", "חטאת", "נמי"]) ∧
    (decreeApplies b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AltarConsumingStolenGoods
