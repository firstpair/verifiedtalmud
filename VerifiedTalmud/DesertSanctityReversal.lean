import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DesertSanctityReversal
open Catalog
set_option autoImplicit false

def reports (p : Person) (n w s : Prop) := (p=«rabbi-yochanan-b-napacha» ∨ p=«rabbi-shimon-b-lakish») ∧ (s ↔ p=«rabbi-yochanan-b-napacha») ∧ (w ↔ (s ↔ ¬n))

def attribution3 : List String := ["אמר", "ר'", "אלעזר", "ר'", "יוחנן", "חזאי", "בחילמא", "דמילתא", "מעליתא", "אמינא", "אמר", "קרא", "לי", "יהיו", "בהוייתן", "יהו"]
def attribution4 : List String := ["ורבי", "יוחנן", "והיה", "כי", "יביאך", "והעברת", "מאי", "עביד", "ליה", "ההוא", "מיבעי", "ליה", "לכדתנא", "דבי", "רבי", "ישמעאל", "עשה", "מצוה", "זו", "שבשבילה", "תיכנס", "לארץ"]
def attribution5 : List String := ["אמר", "ליה", "רב", "מרדכי", "לרב", "אשי", "אתון", "הכי", "מתניתו", "לה", "אנן", "איפכא", "מתנינן", "לה", "רבי", "יוחנן", "אמר", "לא", "קדשו", "בכורות", "במדבר", "וריש", "לקיש", "אמר", "קדשו", "בכורות", "במדבר"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution3.drop 1).take 2 = ["ר'", "אלעזר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution4.drop 14).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rav-mordekhai» then decide ((attribution5.drop 2).take 2 = ["רב", "מרדכי"]) else
  if p = «rav-ashi» then decide ((attribution5.drop 4).take 2 = ["לרב", "אשי"]) else
  false

theorem invariance (n w s u v : Prop) (x : reports «rabbi-yochanan-b-napacha» n w s) (y : reports «rabbi-shimon-b-lakish» n u v) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rav-mordekhai» = true ∧
     participant «rav-ashi» = true) ∧
    ((s ↔ ¬v) ∧ (w ↔ ¬u)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold reports at *
  grind

theorem translation (w s u v : Prop) (x : reports «rabbi-yochanan-b-napacha» False w s) (y : reports «rabbi-yochanan-b-napacha» True u v) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rav-mordekhai» = true ∧
     participant «rav-ashi» = true) ∧
    ((w ↔ ¬u) ∧ (s ↔ v)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold reports at *
  grind

end Talmud.DesertSanctityReversal
