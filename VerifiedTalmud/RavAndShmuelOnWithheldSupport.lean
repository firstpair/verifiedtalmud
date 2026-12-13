import VerifiedTalmud.Catalog
/-! 77a:14–15. Record the initial remedies as separate coordinates for compelling divorce and compelling support. Both reports call for an intervention, but their first remedies do not overlap. Within these two reports the support coordinate distinguishes Shmuel. The model concerns only the initial response and leaves subsequent enforcement outside its scope. -/
namespace Talmud.RavAndShmuelOnWithheldSupport
open Catalog

def paragraph14 : List String := ["אמר", "רב", "האומר", "איני", "זן", "ואיני", "מפרנס", "יוציא", "ויתן", "כתובה", "אזל", "ר'", "אלעזר", "אמרה", "לשמעתא", "קמיה", "דשמואל", "אמר", "אכסוה", "שערי", "לאלעזר", "עד", "שכופין", "אותו", "להוציא", "יכפוהו", "לזון"]
def paragraph15 : List String := ["ורב", "אין", "אדם", "דר", "עם", "נחש", "בכפיפה", "כי", "סליק", "רבי", "זירא", "אשכחיה", "לרבי", "בנימין", "בר", "יפת", "דיתיב", "וקאמר", "לה", "משמיה", "דרבי", "יוחנן", "אמר", "ליה", "על", "דא", "אכסוה", "שערין", "לאלעזר", "בבבל"]

def words : List String := paragraph14 ++ paragraph15
def remedies (p : Person) := if p = «rav» then [true,false] else if p = «shmuel-(amora)» then [false,true] else []

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "האומר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 1 = ["דשמואל"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 12).take 1 = ["אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 48).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 3 = ["יוציא", "ויתן", "כתובה"] ∧
     (words.drop 21).take 6 = ["עד", "שכופין", "אותו", "להוציא", "יכפוהו", "לזון"]) ∧
    ((remedies «rav»).any id = true ∧ (remedies «shmuel-(amora)»).any id = true ∧ ((remedies «rav»).zip (remedies «shmuel-(amora)»)).all (fun pair => pair.1 != pair.2) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Person) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["איני", "זן", "ואיני", "מפרנס"] ∧
     (words.drop 28).take 6 = ["אין", "אדם", "דר", "עם", "נחש", "בכפיפה"]) ∧
    (p = «rav» ∨ p = «shmuel-(amora)» → ((remedies p)[1]? = some true ↔ p = «shmuel-(amora)»)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl) <;> decide

end Talmud.RavAndShmuelOnWithheldSupport
