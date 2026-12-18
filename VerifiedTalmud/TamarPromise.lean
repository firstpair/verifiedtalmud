import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TamarPromise
open Catalog

/- SOURCE: Sotah 10b:3.
MODELING: Yonatan’s joint promise in the Tamar exposition. Use separate royal and prophetic consequences, with no exclusivity assumption. -/

def claim (p : Person) (modest : Prop) (royal : Prop) (prophetic : Prop) := p=«rabbi-yonatan-reported-by-shmuel-bar-nahmani» ∧ (modest → royal ∧ prophetic)

def attribution3 : List String := ["א\"ר", "אלעזר", "שכסתה", "פניה", "בבית", "חמיה", "דא\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "כל", "כלה", "שהיא", "צנועה", "בבית", "חמיה", "זוכה", "ויוצאין", "ממנה", "מלכים", "ונביאים", "מנלן", "מתמר", "נביאים", "דכתיב", "(ישעיהו", "א,", "א)", "חזון", "ישעיהו", "בן", "אמוץ", "מלכים", "מדוד", "ואמר", "רבי", "לוי", "דבר", "זה", "מסורת", "בידינו", "מאבותינו", "אמוץ", "ואמציה", "אחים", "הוו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution3.drop 1).take 1 = ["אלעזר"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((attribution3.drop 7).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «tamar» then decide ((attribution3.drop 24).take 1 = ["מתמר"]) else
  if p = «isaiah» then decide ((attribution3.drop 30).take 2 = ["חזון", "ישעיהו"]) else
  if p = «amoz» then decide ((attribution3.drop 32).take 2 = ["בן", "אמוץ"]) else
  if p = «king-david» then decide ((attribution3.drop 35).take 1 = ["מדוד"]) else
  if p = «rabbi-levi» then decide ((attribution3.drop 37).take 2 = ["רבי", "לוי"]) else
  if p = «amaziah» then decide ((attribution3.drop 45).take 1 = ["ואמציה"]) else
  false

theorem partialDescent (modest : Prop) (royal : Prop) (prophetic : Prop) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «tamar» = true ∧
     participant «isaiah» = true ∧
     participant «amoz» = true ∧
     participant «king-david» = true ∧
     participant «rabbi-levi» = true ∧
     participant «amaziah» = true) ∧
    (royal → ¬prophetic → (claim «rabbi-yonatan-reported-by-shmuel-bar-nahmani» modest royal prophetic ↔ ¬modest)) := by
  refine ⟨by decide, ?_⟩
  unfold claim at *
  grind

theorem evidenceDirection (royal : Prop) (prophetic : Prop) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «tamar» = true ∧
     participant «isaiah» = true ∧
     participant «amoz» = true ∧
     participant «king-david» = true ∧
     participant «rabbi-levi» = true ∧
     participant «amaziah» = true) ∧
    (royal → prophetic → claim «rabbi-yonatan-reported-by-shmuel-bar-nahmani» False royal prophetic ∧ claim «rabbi-yonatan-reported-by-shmuel-bar-nahmani» True royal prophetic) := by
  refine ⟨by decide, ?_⟩
  unfold claim at *
  grind

end Talmud.TamarPromise
