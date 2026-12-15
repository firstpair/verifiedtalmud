import VerifiedTalmud.Catalog
/-! 121a:8–10. The value is 2 if the residue is impure by itself, 1 if it only joins the meat, 0 if it is nullified; the flags mark intent to eat all of it and intent to eat part of it. Full intent makes it impure alone; no intent nullifies it. Same encoding. Intent for an unspecified part: it joins but is not impure alone. Rabbi Avin is the catalog’s Rabbi Avin (Ravin). -/
namespace Talmud.MeatResidueTheKnifeLeft
open Catalog

def paragraph8 : List String := ["האי", "בשר", "שפלטתו", "סכין", "היכי", "דמי", "אי", "דחשיב", "עליה", "אפי'", "באנפי", "נפשיה", "מיטמא", "ואי", "דלא", "חשיב", "עליה", "בטוליה", "בטליה"]
def paragraph9 : List String := ["רבי", "אבין", "ורבי", "מיישא", "חד", "אמר", "מקצתו", "חישב", "עליו"]
def paragraph10 : List String := ["וחד", "אמר", "מקצתו", "פלטתו", "חיה", "ומקצתו", "פלטתו", "סכין"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev residueStatus (intendedAll intendedPart : Bool) : Nat := if intendedAll then 2 else if intendedPart then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 19).take 3 = ["רבי", "אבין", "ורבי"]) else
  if p = «rabbi-meyasha» then decide ((words.drop 21).take 3 = ["ורבי", "מיישא", "חד"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «rabbi-meyasha» = true ∧
     (words.drop 6).take 13 = ["אי", "דחשיב", "עליה", "אפי'", "באנפי", "נפשיה", "מיטמא", "ואי", "דלא", "חשיב", "עליה", "בטוליה", "בטליה"]) ∧
    (residueStatus true p = 2 ∧ residueStatus false false = 0) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «rabbi-meyasha» = true ∧
     (words.drop 25).take 3 = ["מקצתו", "חישב", "עליו"]) ∧
    (residueStatus a true = 1 ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MeatResidueTheKnifeLeft
