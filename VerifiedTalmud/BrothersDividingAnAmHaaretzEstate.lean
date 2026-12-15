import VerifiedTalmud.Catalog
/-! 25b:1–3. A ḥaver and an am ha’aretz who inherit from their father may divide like with like, wheat for wheat and wine for wine. The first flag marks shares of the same kind, the second the same state (both wet or both dry). He may not say: you take wheat and I barley, nor wet against dry; a share of a different kind cannot be chosen whatever its state. -/
namespace Talmud.BrothersDividingAnAmHaaretzEstate
open Catalog

def paragraph1 : List String := ["חבר", "ועם", "הארץ", "שירשו", "את", "אביהם", "עם", "הארץ", "יכול", "לומר", "לו", "טול", "אתה", "חטין", "שבמקום", "פלוני", "ואני", "חטין", "שבמקום", "פלוני"]
def paragraph2 : List String := ["טול", "אתה", "יין", "שבמקום", "פלוני", "ואני", "יין", "שבמקום", "פלוני"]
def paragraph3 : List String := ["אבל", "לא", "יאמר", "לו", "טול", "אתה", "לח", "ואני", "יבש", "טול", "אתה", "חטין", "ואני", "שעורים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev mayDivide (sameKind sameState : Bool) : Bool := sameKind && sameState

theorem textualCase  :
    ((words.drop 11).take 5 = ["טול", "אתה", "חטין", "שבמקום", "פלוני"]) ∧
    (mayDivide true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 38).take 5 = ["טול", "אתה", "חטין", "ואני", "שעורים"]) ∧
    (mayDivide false s = false ∧ mayDivide true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BrothersDividingAnAmHaaretzEstate
