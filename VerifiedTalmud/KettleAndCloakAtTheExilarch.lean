import VerifiedTalmud.Catalog
/-! 48a:2–3. The flag marks an act that produces new heat and does not just keep it. Rabba is taken as Rabba bar Naḥmani. The flag marks a cloth whose owner is particular about it. -/
namespace Talmud.KettleAndCloakAtTheExilarch
open Catalog

def paragraph2 : List String := ["רבה", "ורבי", "זירא", "איקלעו", "לבי", "ריש", "גלותא", "חזיוה", "לההוא", "עבדא", "דאנח", "כוזא", "דמיא", "אפומא", "דקומקומא", "נזהיה", "רבה", "א\"ל", "ר'", "זירא", "מאי", "שנא", "ממיחם", "על", "גבי", "מיחם", "א\"ל", "התם", "אוקומי", "קא", "מוקים", "הכא", "אולודי", "קא", "מוליד"]
def paragraph3 : List String := ["הדר", "חזייה", "דפרס", "דסתודר", "אפומיה", "דכובא", "ואנח", "נטלא", "עילויה", "נזהיה", "רבה", "א\"ל", "ר'", "זירא", "אמאי", "אמר", "ליה", "השתא", "חזית", "לסוף", "חזייה", "דקא", "מעצר", "ליה", "א\"ל", "מאי", "שנא", "מפרונקא", "א\"ל", "התם", "לא", "קפיד", "עילויה", "הכא", "קפיד", "עילויה:"]

def words : List String := paragraph2 ++ paragraph3
abbrev permitted (generatesHeat : Bool) := !generatesHeat
abbrev wringingConcern (particular : Bool) := particular

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 15).take 2 = ["נזהיה", "רבה"]) else
  if p = «rav-zera» then decide ((words.drop 19).take 3 = ["זירא", "מאי", "שנא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 27).take 8 = ["התם", "אוקומי", "קא", "מוקים", "הכא", "אולודי", "קא", "מוליד"]) ∧
    (permitted g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 64).take 7 = ["התם", "לא", "קפיד", "עילויה", "הכא", "קפיד", "עילויה:"]) ∧
    (wringingConcern p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.KettleAndCloakAtTheExilarch
