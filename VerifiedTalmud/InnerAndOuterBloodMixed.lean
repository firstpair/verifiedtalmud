import VerifiedTalmud.Catalog
/-! 81b:16–17. The flag marks placing the outer blood first. Outside first violates the order; inside first brings the outer blood into the Sanctuary and disqualifies it; no order works, so the mixture is poured out. ר"א is taken to be Rabbi Eliezer, as in the mishna and the English. Just as upper placements precede lower ones, inner placements precede outer ones; outside first is not a valid order. -/
namespace Talmud.InnerAndOuterBloodMixed
open Catalog

def paragraph16 : List String := ["גמ׳", "וניפלוג", "נמי", "ר\"א", "בהא"]
def paragraph17 : List String := ["היכי", "ליעביד", "ניתיב", "בחוץ", "והדר", "ניתיב", "לפנים", "כשם", "שמצוה", "להקדים", "עליונים", "לתחתונים", "כך", "מצוה", "להקדים", "פנים", "לחוץ"]

def words : List String := paragraph16 ++ paragraph17
abbrev orderValid (outsideFirst : Bool) : Bool := !outsideFirst
abbrev outerStaysFit (insideFirst : Bool) : Bool := !insideFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 3 = ["וניפלוג", "נמי", "ר\"א"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 4 = ["וניפלוג", "נמי", "ר\"א", "בהא"]) ∧
    ((orderValid o && outerStaysFit (!o)) = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 5 = ["כשם", "שמצוה", "להקדים", "עליונים", "לתחתונים"]) ∧
    (orderValid true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InnerAndOuterBloodMixed
