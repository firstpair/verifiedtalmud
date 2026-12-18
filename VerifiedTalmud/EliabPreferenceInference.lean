import VerifiedTalmud.CatalogAdditions

/-!
SOURCE: Pesachim 66b:9. Eliab’s rejection is read as withdrawal of prior favor rather than simple nonselection.
MODEL: Separate earlier favor and present choice. Treat the marked verb as sufficient for the stronger reading and ordinary nonselection as silent about earlier favor.
-/
namespace Talmud.EliabPreferenceInference
open Catalog

def test (v : Person) (r f c : Prop) := v=«eliab-son-of-jesse» ∧ ((¬c ∧ (r → f)))

def attribution9 : List String := ["אמר", "רבי", "מני", "בר", "פטיש", "כל", "שכועס", "אפילו", "פוסקין", "עליו", "גדולה", "מן", "השמים", "מורידין", "אותו", "מנלן", "מאליאב", "שנאמר", "(שמואל", "א", "יז,", "כח)", "ויחר", "אף", "אליאב", "בדוד", "ויאמר", "למה", "[זה]", "ירדת", "ועל", "מי", "נטשת", "מעט", "הצאן", "ההנה", "במדבר", "אני", "ידעתי", "את", "זדונך", "ואת", "רוע", "לבבך", "כי", "למען", "ראות", "המלחמה", "ירדת", "וכי", "אזל", "שמואל", "לממשחינהו", "בכלהו", "כתיב", "(שמואל", "א", "טז,", "ח)", "לא", "בזה", "בחר", "ה'", "ובאליאב", "כתיב", "(שמואל", "א", "טז,", "ז)", "ויאמר", "ה'", "אל", "שמואל", "אל", "תביט", "אל", "מראהו", "ואל", "גבה", "קומתו", "כי", "מאסתיהו", "מכלל", "דהוה", "רחים", "ליה", "עד", "האידנא:"]

def participant (p : Person) : Bool :=
  if p = «rav-mani-b-patish» then decide ((attribution9.drop 1).take 4 = ["רבי", "מני", "בר", "פטיש"]) else
  if p = «king-david» then decide ((attribution9.drop 25).take 1 = ["בדוד"]) else
  if p = «samuel-(prophet)» then decide ((attribution9.drop 50).take 2 = ["אזל", "שמואל"]) else
  false

theorem criterion (r f : Prop) :
    (participant «rav-mani-b-patish» = true ∧
     participant «king-david» = true ∧
     participant «samuel-(prophet)» = true) ∧
    (test «eliab-son-of-jesse» r f False ∧ ¬test «eliab-son-of-jesse» r (¬f) False ↔ r ∧ f) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (f c : Prop) :
    (participant «rav-mani-b-patish» = true ∧
     participant «king-david» = true ∧
     participant «samuel-(prophet)» = true) ∧
    (test «eliab-son-of-jesse» False f c ∧ ¬test «eliab-son-of-jesse» True f c ↔ ¬f ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.EliabPreferenceInference
