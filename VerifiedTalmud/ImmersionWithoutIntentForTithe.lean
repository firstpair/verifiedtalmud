import VerifiedTalmud.Catalog
/-! 19a:8–11. The flags mark immersion with intent to be pure for second tithe and eating second tithe. Purity for ordinary food does not carry over to tithe. One who immersed without assuming purity is forbidden second tithe but permitted ordinary food, which needs no intent. -/
namespace Talmud.ImmersionWithoutIntentForTithe
open Catalog

def paragraph8 : List String := ["איתיביה", "רבה", "לרב", "נחמן", "הטובל", "לחולין", "והוחזק", "לחולין", "אסור", "למעשר", "הוחזק", "אין", "לא", "הוחזק", "לא"]
def paragraph9 : List String := ["ה\"ק", "אע\"פ", "שהוחזק", "לחולין", "אסור", "למעשר"]
def paragraph10 : List String := ["איתיביה", "טבל", "ולא", "הוחזק", "כאילו", "לא", "טבל", "מאי", "לאו", "כאילו", "לא", "טבל", "כלל"]
def paragraph11 : List String := ["לא", "כאילו", "לא", "טבל", "למעשר", "אבל", "טבל", "לחולין", "הוא", "סבר", "דחי", "קא", "מדחי", "ליה", "נפק", "דק", "ואשכח", "דתניא", "טבל", "ולא", "הוחזק", "אסור", "למעשר", "ומותר", "לחולין"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev pureFor (intendedForTithe forTithe : Bool) := !forTithe || intendedForTithe

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 17).take 4 = ["שהוחזק", "לחולין", "אסור", "למעשר"]) ∧
    (pureFor false m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 55).take 4 = ["אסור", "למעשר", "ומותר", "לחולין"]) ∧
    (pureFor i false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ImmersionWithoutIntentForTithe
