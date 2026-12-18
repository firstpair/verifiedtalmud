import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ImmediateCollectionChallenge
open Catalog

/- SOURCE: Gittin 14a:1–4.
MODELING: Take the benefit proposal in its strong form where grace from the new creditor is necessary. Test Mar Zutra's uniform rule on otherwise eligible transfers only. -/

def benefit (delay : Prop) (transferred : Prop) := transferred → delay

def uniform (p : Person) (transferred : Prop) := p=«mar-zutra» ∧ transferred

def attribution2 : List String := ["א\"ל", "הונא", "מר", "בריה", "דרב", "נחמיה", "לרב", "אשי", "אלא", "מעתה", "כגון", "הני", "דבי", "בר", "אלישיב", "דכפתי", "ושקלי", "לאלתר", "ה\"נ", "דלא", "קנו"]
def attribution4 : List String := ["אלא", "אמר", "מר", "זוטרא", "הני", "תלת", "מילי", "שוינהו", "רבנן", "כהלכתא", "בלא", "טעמא", "חדא", "הא", "ואידך", "דאמר", "רב", "יהודה", "אמר", "שמואל", "הכותב", "כל", "נכסיו", "לאשתו", "לא", "עשאה", "אלא", "אפיטרופיא", "ואידך", "דאמר", "רב", "חנניא", "המשיא", "אשה", "לבנו", "גדול", "בבית", "קנאו"]

def participant (p : Person) : Bool :=
  if p = «huna-mar-grandson-of-rav-nehemya» then decide ((attribution2.drop 1).take 5 = ["הונא", "מר", "בריה", "דרב", "נחמיה"]) else
  if p = «rav-ashi» then decide ((attribution2.drop 6).take 2 = ["לרב", "אשי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution4.drop 16).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((attribution4.drop 19).take 1 = ["שמואל"]) else
  if p = «rav-hananya» then decide ((attribution4.drop 30).take 2 = ["רב", "חנניא"]) else
  false

theorem immediateCreditor (delay : Prop) (transferred : Prop) : (participant «huna-mar-grandson-of-rav-nehemya» = true ∧
     participant «rav-ashi» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-hananya» = true) ∧
    (uniform «mar-zutra» transferred → (¬benefit delay transferred ↔ ¬delay)) := by
  refine ⟨by decide, ?_⟩
  unfold benefit uniform at *
  grind

theorem nonuniformAlternative (transferred : Prop) : (participant «huna-mar-grandson-of-rav-nehemya» = true ∧
     participant «rav-ashi» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-hananya» = true) ∧
    (benefit True transferred → benefit False transferred → ¬transferred ∧ ¬uniform «mar-zutra» transferred) := by
  refine ⟨by decide, ?_⟩
  unfold benefit uniform at *
  grind

end Talmud.ImmediateCollectionChallenge
