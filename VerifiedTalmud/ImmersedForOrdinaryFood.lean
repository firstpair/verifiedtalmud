import VerifiedTalmud.Catalog
/-! 31b:7–10. The flags mark immersion, intent to be presumed pure, and food of second tithe. Immersion with intent only for ordinary food is the second flag false, and second tithe remains forbidden. The baraita supports Rav Naḥman: immersion without intent permits ordinary food and not second tithe. The flags mark immersion, intent and second tithe. -/
namespace Talmud.ImmersedForOrdinaryFood
open Catalog

def paragraph7 : List String := ["איתיביה", "רבא", "לרב", "נחמן", "טבל", "לחולין", "והוחזק", "לחולין", "אסור", "למעשר", "הוחזק", "אין", "לא", "הוחזק", "לא"]
def paragraph8 : List String := ["הכי", "קאמר", "אע\"פ", "שהוחזק", "לחולין", "אסור", "למעשר"]
def paragraph9 : List String := ["איתיביה", "טבל", "ולא", "הוחזק", "כאילו", "לא", "טבל", "מאי", "לאו", "כאילו", "לא", "טבל", "כלל"]
def paragraph10 : List String := ["לא", "כאילו", "לא", "טבל", "למעשר", "אבל", "טבל", "לחולין", "הוא", "סבר", "דיחויי", "קא", "מדחי", "ליה", "נפק", "דק", "ואשכח", "דתניא", "טבל", "ולא", "הוחזק", "מותר", "לחולין", "ואסור", "למעשר"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev permitted (immersed intended forTithe : Bool) := immersed && (intended || !forTithe)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 3 = ["רבא", "לרב", "נחמן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase (i t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 6 = ["טבל", "לחולין", "והוחזק", "לחולין", "אסור", "למעשר"]) ∧
    (permitted true false true = false ∧ permitted true true true = true ∧ permitted false i t = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases t <;> decide

theorem consequence (i f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 53).take 7 = ["טבל", "ולא", "הוחזק", "מותר", "לחולין", "ואסור", "למעשר"]) ∧
    (permitted true i false = true ∧ permitted true false true = false ∧ permitted false i f = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases f <;> decide

end Talmud.ImmersedForOrdinaryFood
