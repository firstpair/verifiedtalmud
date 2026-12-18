import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ZibaLineage
open Catalog

/- SOURCE: Yevamot 62a:14.
MODELING: Rav's denial of legal descent is challenged with Ziba's household count. Ordinary denotes descriptive kinship. Test whether descriptive kinship entails legal lineage. -/

def account (p : Person) (sons : Nat) (servants : Nat) (legal : Prop) (ordinary : Prop) := p=rav ∧ sons=15 ∧ servants=20 ∧ ¬legal ∧ (0<sons → ordinary)

def bridge (legal : Prop) (ordinary : Prop) := ordinary → legal

def attribution14 : List String := ["אמר", "רב", "הכל", "מודין", "בעבד", "שאין", "לו", "חייס", "דכתיב", "(בראשית", "כב,", "ה)", "שבו", "לכם", "פה", "עם", "החמור", "עם", "הדומה", "לחמור", "מיתיבי", "(שמואל", "ב", "ט,", "י)", "ולציבא", "חמשה", "עשר", "בנים", "ועשרים", "עבדים", "אמר", "רב", "אחא", "בר", "יעקב", "כפר", "בן", "בקר"]

def participant (p : Person) : Bool :=
  if p = «tsiva» then decide ((attribution14.drop 25).take 1 = ["ולציבא"]) else
  if p = «rav-aha-b-yaakov» then decide ((attribution14.drop 32).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem descriptiveCounterexample (sons : Nat) (servants : Nat) (legal : Prop) (ordinary : Prop) : (participant «tsiva» = true ∧
     participant «rav-aha-b-yaakov» = true) ∧
    (account rav sons servants legal ordinary → ordinary ∧ ¬bridge legal ordinary) := by
  refine ⟨by decide, ?_⟩
  unfold account bridge at *
  grind

theorem separateCounts (sons : Nat) (servants : Nat) (legal : Prop) (ordinary : Prop) : (participant «tsiva» = true ∧
     participant «rav-aha-b-yaakov» = true) ∧
    (account rav sons servants legal ordinary → sons+servants=35 ∧ servants=sons+5 ∧ ¬legal) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

end Talmud.ZibaLineage
