import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 85b:2-4. Rabbi Ammi’s pearl decision and Rav Nahman’s goblet decision rely on the same two grounds subject to access.
MODEL: Model the stated evidentiary route through insufficient wealth, a distinctive sign and no regular access, not all possible proof.
-/
namespace Talmud.DepositorAccessAnalogy
open Catalog

def test (v : Person) (i s a : Prop) := (v=«rabbi-ammi» ∨ v=«rav-nachman-b-yaakov») ∧ i ∧ s ∧ ¬a

def attribution2 : List String := ["ההוא", "גברא", "דאפקיד", "שב", "מרגניתא", "דציירי", "בסדינא", "בי", "רבי", "מיאשא", "בר", "בריה", "דר'", "יהושע", "בן", "לוי", "שכיב", "ר'", "מיאשא", "ולא", "פקיד", "אתו", "לקמיה", "דר'", "אמי", "א\"ל", "חדא", "דידענא", "ביה", "בר'", "מיאשא", "בר", "בריה", "דר'", "יהושע", "בן", "לוי", "דלא", "אמיד", "ועוד", "הא", "קא", "יהיב", "סימנא"]
def attribution4 : List String := ["ההוא", "גברא", "דאפקיד", "כסא", "דכספא", "בי", "חסא", "שכיב", "חסא", "ולא", "פקיד", "אתו", "לקמיה", "דרב", "נחמן", "אמר", "להו", "ידענא", "ביה", "בחסא", "דלא", "אמיד", "ועוד", "הא", "קא", "יהיב", "סימנא", "ולא", "אמרן", "אלא", "דלא", "רגיל", "דעייל", "ונפיק", "להתם", "אבל", "רגיל", "דעייל", "ונפיק", "להתם", "אימר", "איניש", "אחרינא", "אפקיד", "ואיהו", "מיחזא", "חזא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-miasha-b-b-r-yehoshua» then decide ((attribution2.drop 16).take 3 = ["שכיב", "ר'", "מיאשא"]) else
  if p = «hasa-ketubot-85b» then decide ((attribution4.drop 7).take 2 = ["שכיב", "חסא"]) else
  false

theorem criterion (i s a : Prop) (h : test «rabbi-ammi» i s a) :
    (participant «rabbi-miasha-b-b-r-yehoshua» = true ∧
     participant «hasa-ketubot-85b» = true) ∧
    (test «rav-nachman-b-yaakov» i s a ∧ ¬test «rav-nachman-b-yaakov» i s (¬a)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-ammi»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (i s a b : Prop) :
    (participant «rabbi-miasha-b-b-r-yehoshua» = true ∧
     participant «hasa-ketubot-85b» = true) ∧
    (test «rabbi-ammi» i s a ∧ ¬test «rav-nachman-b-yaakov» i s b ↔ i ∧ s ∧ ¬a ∧ b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-ammi»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.DepositorAccessAnalogy
