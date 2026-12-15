import VerifiedTalmud.Catalog
/-! 120b:6–8. Test Rabbi Yosei’s exception for wine already brought. Limit the domain to the fruit and liquid examples here. Allow the target rule to vary independently because the source has special recitation and placement duties. Both values are compatible with the source result. -/
namespace Talmud.YoseisPressedGrapeException
open Catalog

def paragraph6 : List String := ["גמרינן", "מבכורים", "ובכורים", "גופייהו", "מנלן"]
def paragraph7 : List String := ["דתני", "ר'", "יוסי", "פרי", "פרי", "אתה", "מביא", "ואי", "אתה", "מביא", "משקה", "הביא", "ענבים", "ודרכן", "מנין", "תלמוד", "לומר", "(דברים", "כו,", "ב)", "תביא"]
def paragraph8 : List String := ["איכא", "למיפרך", "מה", "לבכורים", "שכן", "טעונין", "קרייה", "והנחה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev ordinary (liquid : Bool) := !liquid
abbrev fulfilled (liquid pressedGrapes : Bool) := ordinary liquid || pressedGrapes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (l g : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 9).take 7 = ["פרי", "אתה", "מביא", "ואי", "אתה", "מביא", "משקה"] ∧
     (words.drop 16).take 4 = ["הביא", "ענבים", "ודרכן", "מנין"]) ∧
    (ordinary l ≠ fulfilled l g ↔ l = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases g <;> decide

theorem consequence (target : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 26).take 8 = ["איכא", "למיפרך", "מה", "לבכורים", "שכן", "טעונין", "קרייה", "והנחה"]) ∧
    (fulfilled true true = true ∧ (fulfilled true true = target ↔ target = true)) := by
  refine ⟨by decide, ?_⟩
  cases target <;> decide

end Talmud.YoseisPressedGrapeException
