import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.JosephAncestryArgument
open Catalog

/- SOURCE: Berakhot 20a:7–8.
MODELING: Represent the protection Yohanan invokes and the separate analogy for Joseph's descendants. Treat it as a premise in the narrative, without asserting a causal mechanism. -/

def claim (p : Person) (lineage : Prop) := p=«rabbi-yochanan-b-napacha» ∧ lineage

def analogy (p : Person) (lineage : Prop) (affected : Prop) := p=«rabbi-yose-b-chanina» ∧ (lineage → ¬affected)

def attribution7 : List String := ["ר'", "יוחנן", "הוה", "רגיל", "דהוה", "קא", "אזיל", "ויתיב", "אשערי", "דטבילה", "אמר", "כי", "סלקן", "בנות", "ישראל", "ואתיין", "מטבילה", "מסתכלן", "בי", "ונהוי", "להו", "זרעא", "דשפירי", "כוותי", "אמרי", "ליה", "רבנן", "לא", "קא", "מסתפי", "מר", "מעינא", "בישא", "אמר", "להו", "אנא", "מזרעא", "דיוסף", "קא", "אתינא", "דלא", "שלטא", "ביה", "עינא", "בישא", "דכתיב", "(בראשית", "מט,", "כב)", "בן", "פורת", "יוסף", "בן", "פורת", "עלי", "עין", "ואמר", "רבי", "אבהו", "אל", "תקרי", "עלי", "עין", "אלא", "עולי", "עין"]

def participant (p : Person) : Bool :=
  if p = «joseph» then decide ((attribution7.drop 36).take 2 = ["מזרעא", "דיוסף"]) else
  if p = «rabbi-abahu» then decide ((attribution7.drop 57).take 2 = ["רבי", "אבהו"]) else
  false

theorem conclusionOfTheReply (lineage : Prop) (affected : Prop) (visibility : Prop) : (participant «joseph» = true ∧
     participant «rabbi-abahu» = true) ∧
    (claim «rabbi-yochanan-b-napacha» lineage → analogy «rabbi-yose-b-chanina» lineage affected → visibility → ¬affected ∧ ¬(visibility → affected)) := by
  refine ⟨by decide, ?_⟩
  unfold claim analogy at *
  grind

theorem noDescentInferred (affected : Prop) : (participant «joseph» = true ∧
     participant «rabbi-abahu» = true) ∧
    (¬affected → analogy «rabbi-yose-b-chanina» False affected ∧ analogy «rabbi-yose-b-chanina» True affected) := by
  refine ⟨by decide, ?_⟩
  unfold analogy at *
  grind

end Talmud.JosephAncestryArgument
