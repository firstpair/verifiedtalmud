import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 92a:2–3. Party 1 is Jacob and party 2 the angel. The second verse, “for you have striven with God,” decides it. The angel’s request “let me go” shows that the angel wept to Jacob. -/
namespace Talmud.JacobAndTheAngelWhoWept
open Catalog

def paragraph2 : List String := ["(הושע", "יב,", "ה)", "וישר", "אל", "מלאך", "ויוכל", "בכה", "ויתחנן", "לו", "איני", "יודע", "מי", "נעשה", "שר", "למי", "כשהוא", "אומר", "(בראשית", "לב,", "כט)", "כי", "שרית", "עם", "אלהים", "הוי", "אומר", "יעקב", "נעשה", "שר", "למלאך"]
def paragraph3 : List String := ["בכה", "ויתחנן", "לו", "איני", "יודע", "מי", "בכה", "למי", "כשהוא", "אומר", "ויאמר", "שלחני", "הוי", "אומר", "מלאך", "בכה", "ליעקב"]

def words : List String := paragraph2 ++ paragraph3
abbrev overcame (p : Person) : Option Nat := if p = «jacob» then some 2 else none
abbrev weptTo (party : Nat) : Option Nat := if party = 2 then some 1 else none

def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((words.drop 27).take 4 = ["יעקב", "נעשה", "שר", "למלאך"]) else
  false


def participant (p : Person) : Bool :=
  if p = «hoshea-(the-prophet)» then decide ((paragraph2.drop 0).take 1 = ["(הושע"]) else
  false

theorem textualCase  :
    (participant «hoshea-(the-prophet)» = true) ∧
    ((inPassage «jacob» = true ∧
     (words.drop 25).take 6 = ["הוי", "אומר", "יעקב", "נעשה", "שר", "למלאך"]) ∧
    (overcame «jacob» = some 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «hoshea-(the-prophet)» = true) ∧
    ((inPassage «jacob» = true ∧
     (words.drop 43).take 5 = ["הוי", "אומר", "מלאך", "בכה", "ליעקב"]) ∧
    (weptTo 2 = some 1 ∧ weptTo 1 = none)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JacobAndTheAngelWhoWept
