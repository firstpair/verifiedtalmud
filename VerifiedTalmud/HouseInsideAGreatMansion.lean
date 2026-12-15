import VerifiedTalmud.Catalog
/-! 61b:2–4. The flags mark a place where everyone calls the mansion a house and a deed that says the seller reserved nothing. Naming the outer boundaries only widened the boundaries; the mansion itself is not sold. The seller could have written that he reserved nothing in this sale; since he did not, only the house passes. Had he written it, the mansion would pass too. -/
namespace Talmud.HouseInsideAGreatMansion
open Catalog

def paragraph2 : List String := ["כדרב", "נחמן", "דאמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "המוכר", "בית", "לחבירו", "בבירה", "גדולה", "אע\"פ", "שמצר", "לו", "מצרים", "החיצונים", "מצרים", "הרחיב", "לו"]
def paragraph3 : List String := ["היכי", "דמי", "אילימא", "דקרו", "ליה", "לבית", "בית", "ולבירה", "בירה", "פשיטא", "בית", "זבין", "ליה", "בירה", "לא", "זבין", "ליה", "אלא", "דלבירה", "נמי", "קרו", "לה", "בית", "כוליה", "זבין", "ליה"]
def paragraph4 : List String := ["לא", "צריכא", "דרובא", "קרו", "ליה", "לבית", "בית", "לבירה", "בירה", "ואיכא", "נמי", "דלבירה", "קרו", "ליה", "בית", "מהו", "דתימא", "כוליה", "זבין", "ליה", "קמ\"ל", "מדהוה", "ליה", "למכתב", "ולא", "שיירית", "בזביני", "אלין", "כלום", "ולא", "כתב", "שמע", "מינה", "שיורי", "שייר"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mansionSold (allCallItHouse wroteNothingReserved : Bool) : Bool := allCallItHouse || wroteNothingReserved

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 3 = ["דאמר", "רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 5).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 19).take 3 = ["מצרים", "הרחיב", "לו"]) ∧
    (mansionSold false false = false ∧ mansionSold true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 72).take 4 = ["ולא", "שיירית", "בזביני", "אלין"]) ∧
    (mansionSold false true = true ∧ mansionSold false false = false ∧ mansionSold a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HouseInsideAGreatMansion
