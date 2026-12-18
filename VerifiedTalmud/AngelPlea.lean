import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 32a:7. Rabbi Eliezer son of Rabbi Yose the Galilean places the lone favorable plea inside one angel’s own assessment.
MODEL: Test the precise one-in-a-thousand example against a hypothetical majority test. Replication is arithmetic only.
-/
namespace Talmud.AngelPlea
open Catalog

def plea (v : Person) (good bad : Nat) :=
  v=«rabbi-eliezer-b-r-yose-hagelili» ∧ good=1 ∧ good+bad=1000

def attribution7 : List String := ["ואלו", "הן", "פרקליטין", "של", "אדם", "תשובה", "ומעשים", "טובים", "ואפי'", "תשע", "מאות", "ותשעים", "ותשעה", "מלמדים", "עליו", "חובה", "ואחד", "מלמד", "עליו", "זכות", "ניצול", "שנאמר", "(איוב", "לג,", "כג)", "אם", "יש", "עליו", "מלאך", "מליץ", "אחד", "מני", "אלף", "להגיד", "לאדם", "ישרו", "ויחננו", "ויאמר", "פדעהו", "מרדת", "שחת", "וגו':", "ר'", "אליעזר", "בנו", "של", "ר'", "יוסי", "הגלילי", "אומר", "אפילו", "תשע", "מאות", "ותשעים", "ותשעה", "באותו", "מלאך", "לחובה", "ואחד", "לזכות", "ניצול", "שנאמר", "מליץ", "אחד", "מני", "אלף:"]

def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((attribution7.drop 22).take 3 = ["(איוב", "לג,", "כג)"]) else
  if p = «rabbi-yose-hagelili» then decide ((attribution7.drop 47).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem outvoted (g b : Nat) (h : plea «rabbi-eliezer-b-r-yose-hagelili» g b) :
    (participant «book-of-job» = true ∧
     participant «rabbi-yose-hagelili» = true) ∧
    (b-g=998 ∧ ¬(2*g≥g+b)) := by
  refine ⟨by decide, ?_⟩
  unfold plea at h; omega

theorem copies (g b k : Nat) (h : plea «rabbi-eliezer-b-r-yose-hagelili» g b) (p : 0<k) :
    (participant «book-of-job» = true ∧
     participant «rabbi-yose-hagelili» = true) ∧
    (0<g*k ∧ g*k<b*k ∧ (b*k+g*k)=1000*k) := by
  refine ⟨by decide, ?_⟩
  unfold plea at h; have x : g=1 := by omega
  have y : b=999 := by omega
  rw [x,y]; omega

end Talmud.AngelPlea
