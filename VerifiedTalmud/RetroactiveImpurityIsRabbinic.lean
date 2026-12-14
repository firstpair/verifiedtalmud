import VerifiedTalmud.Catalog
/-! 16a:1–2. The first flag marks impurity after the start, the second the retroactive period. From now on the impurity is by Torah law; the retroactive impurity is rabbinic. Rabbi Yose is the Tanna Rabbi Yose ben Ḥalafta. She has a flow on three consecutive days; the definition counts the days. -/
namespace Talmud.RetroactiveImpurityIsRabbinic
open Catalog

def paragraph1 : List String := ["וא\"ל", "רבי", "יוסי", "קאי", "כותיך", "דאמר", "מכאן", "ולהבא", "מטמא", "והא", "רבי", "יוסי", "למפרע", "הוא", "דאמר", "מאי", "למפרע", "מדרבנן"]
def paragraph2 : List String := ["ורבי", "יוסי", "מכדי", "סבר", "מקצת", "היום", "ככולו", "זבה", "גמורה", "דמייתא", "קרבן", "היכי", "משכחת", "לה", "כיון", "דחזיא", "בפלגיה", "דיומא", "אידך", "פלגיה", "דיומא", "סליק", "לה", "לשימור", "אב\"א", "דקא", "שפעה", "תלתא", "תלתא", "יומי", "בהדי", "הדדי", "ואב\"א", "דחזיא", "תלתא", "יומי", "סמוך", "לשקיעת", "החמה", "דלא", "הואי", "שהות", "דסליק", "ליה", "למניינא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev impuritySource (afterStart retroactive : Bool) : String := if afterStart then "Torah" else if retroactive then "rabbinic" else "pure"
abbrev fullZava (consecutiveDays : Nat) : Bool := 3 ≤ consecutiveDays

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 4 = ["רבי", "יוסי", "קאי", "כותיך"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 15).take 3 = ["מאי", "למפרע", "מדרבנן"]) ∧
    (impuritySource true false = "Torah" ∧ impuritySource false true = "rabbinic") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 43).take 5 = ["דקא", "שפעה", "תלתא", "תלתא", "יומי"]) ∧
    (fullZava 3 = true ∧ fullZava 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RetroactiveImpurityIsRabbinic
