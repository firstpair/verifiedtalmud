import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MitreCorrelation
open Catalog

/- SOURCE: Gittin 7a:14–15.
MODELING: Hisda’s reading with two persons applying the same garland permission. Model permission, not actual dress. -/

def paired (p : Person) (mitre : Prop) (first : Prop) (second : Prop) := p=«rav-chisda» ∧ (first ↔ mitre) ∧ (second ↔ mitre)

def attribution14 : List String := ["אדהכי", "קם", "רב", "הונא", "לאפנויי", "א\"ל", "רב", "חסדא", "קרא", "כתיב", "(יחזקאל", "כא,", "ג)", "כה", "אמר", "ה'", "אלהים", "הסר", "המצנפת", "והרם", "העטרה", "זאת", "לא", "זאת", "השפלה", "הגבה", "והגבוה", "השפיל"]

def participant (p : Person) : Bool :=
  if p = «rav-huna» then decide ((attribution14.drop 2).take 2 = ["רב", "הונא"]) else
  if p = «ezekiel» then decide ((attribution14.drop 10).take 1 = ["(יחזקאל"]) else
  false

theorem noIndividualSplit (mitre : Prop) (first : Prop) (second : Prop) : (participant «rav-huna» = true ∧
     participant «ezekiel» = true) ∧
    (paired «rav-chisda» mitre first second → (first ↔ second)) := by
  refine ⟨by decide, ?_⟩
  unfold paired at *
  grind

theorem collectiveRemoval (mitre : Prop) (first : Prop) (second : Prop) : (participant «rav-huna» = true ∧
     participant «ezekiel» = true) ∧
    (paired «rav-chisda» mitre first second → (¬mitre ↔ ¬first ∨ ¬second)) := by
  refine ⟨by decide, ?_⟩
  unfold paired at *
  grind

end Talmud.MitreCorrelation
