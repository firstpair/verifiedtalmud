import VerifiedTalmud.Catalog
/-! 63a:1–2. If slaughter counts only at its end and one is bound by the first words, as in Rava’s reading of the dispute, whichever group was named first is the one the offering serves. The first flag is whether the circumcised were named first; the second asks about the circumcised. Then the intention for the circumcised takes effect and the intention for the uncircumcised does not; with the order reversed the reverse holds. -/
namespace Talmud.FirstNamedGroupAtSlaughter
open Catalog

def paragraph1 : List String := ["לימא", "קסברי", "אחרים", "אינה", "לשחיטה", "אלא", "בסוף", "וכדרבא", "דאמר", "רבא", "עדיין", "היא", "מחלוקת"]
def paragraph2 : List String := ["הילכך", "הקדים", "מולין", "לערלים", "מולין", "חיילי", "ערלים", "לא", "חיילי", "הקדים", "ערלים", "למולין", "ערלים", "חיילי", "מולין", "לא", "חיילי"]

def words : List String := paragraph1 ++ paragraph2
abbrev bound (circumcisedFirst forCircumcised : Bool) := circumcisedFirst == forCircumcised

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 10 = ["אינה", "לשחיטה", "אלא", "בסוף", "וכדרבא", "דאמר", "רבא", "עדיין", "היא", "מחלוקת"]) ∧
    (bound c c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 8 = ["הקדים", "מולין", "לערלים", "מולין", "חיילי", "ערלים", "לא", "חיילי"]) ∧
    (bound c true = c ∧ bound c false = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FirstNamedGroupAtSlaughter
