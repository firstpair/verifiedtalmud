import VerifiedTalmud.Catalog
/-! 31b:8–9. The number is recorded as he states it. Rabbi Elazar ben Azarya’s saying in the same paragraph concerns the foreskin and gives no number. The second flag marks an act that the Sabbath permits anyway. Circumcision is done even without that. -/
namespace Talmud.ThirteenCovenantsAndSabbath
open Catalog

def paragraph8 : List String := ["רבי", "אלעזר", "בן", "עזריה", "אומר", "מאוסה", "היא", "הערלה", "שנתגנו", "בה", "רשעים", "שנאמר", "כי", "כל", "הגוים", "ערלים", "(ירמיהו", "ט,", "כה)", "רבי", "ישמעאל", "אומר", "גדולה", "מילה", "שנכרתו", "עליה", "שלוש", "עשרה", "בריתות"]
def paragraph9 : List String := ["רבי", "יוסי", "אומר", "גדולה", "מילה", "שדוחה", "את", "השבת", "חמורה"]

def words : List String := paragraph8 ++ paragraph9
abbrev covenantsCited (p : Person) : Option Nat := if p = «rabbi-yishmael-b-elisha» then some 13 else none
abbrev doneOnSabbath (isCircumcision otherwisePermitted : Bool) := isCircumcision || otherwisePermitted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 0).take 4 = ["רבי", "אלעזר", "בן", "עזריה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 19).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 29).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 24).take 5 = ["שנכרתו", "עליה", "שלוש", "עשרה", "בריתות"]) ∧
    (covenantsCited «rabbi-yishmael-b-elisha» = some 13) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 32).take 5 = ["גדולה", "מילה", "שדוחה", "את", "השבת"]) ∧
    (doneOnSabbath true o = true ∧ (doneOnSabbath false o = true ↔ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ThirteenCovenantsAndSabbath
