import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 101a:6–8. Encode extension of the precedent under discussion. Only Rabbi Yehoshua’s view coupled with the reverse transfer separates the broad reading from the directional one. If the readings agree for transfers in both directions, the disputed extension must be outside the Rabbi Yehoshua branch. Agreement in the original direction alone gives no such information. -/
namespace Talmud.ShmuelAndTheDirectionOfTheTransfer
open Catalog

def paragraph6 : List String := ["לימא", "רב", "דאמר", "כר\"א", "ושמואל", "דאמר", "כרבי", "יהושע"]
def paragraph7 : List String := ["אליבא", "דר\"א", "כולי", "עלמא", "לא", "פליגי"]
def paragraph8 : List String := ["כי", "פליגי", "אליבא", "דרבי", "יהושע", "שמואל", "כר'", "יהושע", "ורב", "עד", "כאן", "לא", "קאמר", "ר'", "יהושע", "התם", "אלא", "מדידה", "לדידיה", "אבל", "מדידיה", "לדידה", "לא:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
def extendsRule (yehoshua fromHer broad : Bool) := yehoshua && (fromHer || broad)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 1 = ["שמואל"]) else
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 17).take 2 = ["דרבי", "יהושע"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((paragraph6.drop 3).take 1 = ["כר\"א"]) else
  false

theorem textualCase (y h : Bool) :
    (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 6 = ["אליבא", "דר\"א", "כולי", "עלמא", "לא", "פליגי"] ∧
     (words.drop 14).take 5 = ["כי", "פליגי", "אליבא", "דרבי", "יהושע"] ∧
     (words.drop 30).take 7 = ["אלא", "מדידה", "לדידיה", "אבל", "מדידיה", "לדידה", "לא:"]) ∧
    (extendsRule y h true ≠ extendsRule y h false ↔ y = true ∧ h = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases y <;> cases h <;> decide

theorem consequence (y : Bool) :
    (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 19).take 3 = ["שמואל", "כר'", "יהושע"] ∧
     (words.drop 30).take 3 = ["אלא", "מדידה", "לדידיה"]) ∧
    ((extendsRule y true true = extendsRule y true false ∧ extendsRule y false true = extendsRule y false false) ↔ y = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.ShmuelAndTheDirectionOfTheTransfer
