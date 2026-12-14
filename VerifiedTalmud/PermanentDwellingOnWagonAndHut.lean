import VerifiedTalmud.Catalog
/-! 7b:15–17. The first flag marks the view that a sukka must be a permanent dwelling, which the Gemara ascribes to Rabban Gamliel; the second marks a structure that moves. The dissenting view, attributed in the passage by abbreviation to Rabbi Akiva, is modeled by the first flag being false and is not linked. The first flag marks Rabbi Eliezer’s requirement of a permanent dwelling and the second a roof distinct from the walls. The Rabbis, who do not require a permanent dwelling, accept the hut either way. -/
namespace Talmud.PermanentDwellingOnWagonAndHut
open Catalog

def paragraph15 : List String := ["רבן", "גמליאל", "דתניא", "העושה", "סוכתו", "בראש", "העגלה", "או", "בראש", "הספינה", "רבן", "גמליאל", "פוסל", "ור\"ע", "מכשיר"]
def paragraph16 : List String := ["בית", "שמאי", "דתנן", "מי", "שהיה", "ראשו", "ורובו", "בסוכה", "ושולחנו", "בתוך", "הבית", "בית", "שמאי", "פוסלין", "ובית", "הלל", "מכשירין"]
def paragraph17 : List String := ["רבי", "אליעזר", "דתנן", "העושה", "סוכתו", "כמין", "צריף", "או", "שסמכה", "לכותל", "רבי", "אליעזר", "פוסל", "לפי", "שאין", "לה", "גג", "וחכמים", "מכשירין"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev fitAtop (permanentRequired mobile : Bool) := !(permanentRequired && mobile)
abbrev fitWithoutRoof (permanentRequired hasRoof : Bool) := !permanentRequired || hasRoof

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 10).take 3 = ["רבן", "גמליאל", "פוסל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 42).take 3 = ["רבי", "אליעזר", "פוסל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 10 = ["העושה", "סוכתו", "בראש", "העגלה", "או", "בראש", "הספינה", "רבן", "גמליאל", "פוסל"]) ∧
    (fitAtop true true = false ∧ fitAtop false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (h p : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 42).take 9 = ["רבי", "אליעזר", "פוסל", "לפי", "שאין", "לה", "גג", "וחכמים", "מכשירין"]) ∧
    (fitWithoutRoof true false = false ∧ fitWithoutRoof false h = true ∧ fitWithoutRoof p true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

end Talmud.PermanentDwellingOnWagonAndHut
