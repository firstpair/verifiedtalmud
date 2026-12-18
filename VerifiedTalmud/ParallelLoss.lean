import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 66b:7. Rav’s pride argument and Resh Lakish’s anger argument (§§6–8) have parallel conclusions.
MODEL: Compare sufficient conditions on the same scholar or prophet. The reported losses are episodic.
-/
namespace Talmud.ParallelLoss
open Catalog

def explains (v : Person) (pride anger loss : Prop) :=
  ((v=«rav» ∧ pride) ∨ (v=«rabbi-shimon-b-lakish» ∧ anger)) → loss

def attribution7 : List String := ["ר\"ל", "אמר", "כל", "אדם", "שכועס", "אם", "חכם", "הוא", "חכמתו", "מסתלקת", "ממנו", "אם", "נביא", "הוא", "נבואתו", "מסתלקת", "ממנו", "אם", "חכם", "הוא", "חכמתו", "מסתלקת", "ממנו", "ממשה", "דכתיב", "(במדבר", "לא,", "יד)", "ויקצוף", "משה", "על", "פקודי", "החיל", "וגו'", "וכתיב", "(במדבר", "לא,", "כא)", "ויאמר", "אלעזר", "הכהן", "אל", "אנשי", "הצבא", "הבאים", "למלחמה", "זאת", "חוקת", "התורה", "אשר", "צוה", "ה'", "את", "משה", "וגו'", "מכלל", "דמשה", "איעלם", "מיניה"]
def attribution8 : List String := ["אם", "נביא", "הוא", "נבואתו", "מסתלקת", "ממנו", "מאלישע", "דכתיב", "(מלכים", "ב", "ג,", "יד)", "לולי", "פני", "יהושפט", "מלך", "יהודה", "אני", "נושא", "אם", "אביט", "אליך", "ואם", "אראך", "וגו'", "וכתיב", "(מלכים", "ב", "ג,", "טו)", "ועתה", "קחו", "לי", "מנגן", "והיה", "כנגן", "המנגן", "ותהי", "עליו", "יד", "ה'", "וגו'"]

def participant (p : Person) : Bool :=
  if p = «moses» then decide ((attribution7.drop 23).take 1 = ["ממשה"]) else
  if p = «elazar» then decide ((attribution7.drop 39).take 2 = ["אלעזר", "הכהן"]) else
  if p = «elisha» then decide ((attribution8.drop 6).take 1 = ["מאלישע"]) else
  if p = «yehoshafat» then decide ((attribution8.drop 14).take 1 = ["יהושפט"]) else
  false

theorem joint (p a l : Prop) :
    (participant «moses» = true ∧
     participant «elazar» = true) ∧
    ((explains «rav» p a l ∧ explains «rabbi-shimon-b-lakish» p a l) ↔
    l ∨ (¬p ∧ ¬a)) := by
  refine ⟨by decide, ?_⟩
  simp [explains,«rav»,«rabbi-shimon-b-lakish»]; grind

theorem separate (p a : Prop) :
    (participant «moses» = true ∧
     participant «elazar» = true) ∧
    ((∀ l, explains «rav» p a l ↔ explains «rabbi-shimon-b-lakish» p a l) ↔ (p↔a)) := by
  refine ⟨by decide, ?_⟩
  simp [explains,«rav»,«rabbi-shimon-b-lakish»]
  constructor
  · intro h; have b := h False; grind
  · intro h; grind

def cited (v subject : Person) :=
  (v=«rav» ∧ (subject=«hillel» ∨ subject=«deborah»)) ∨
  (v=«rabbi-shimon-b-lakish» ∧ (subject=«moses» ∨ subject=«elisha»))

def prophetic (p : Person) := p=«deborah» ∨ p=«elisha»

theorem sameRole (classify : Prop → Prop) :
    (participant «elisha» = true ∧
     participant «yehoshafat» = true) ∧
    (¬∀ p, cited «rav» p ↔ classify (prophetic p)) := by
  refine ⟨by decide, ?_⟩
  intro h
  have a := h «deborah»
  have b := h «elisha»
  simp [cited,prophetic,«deborah»,«elisha»,«hillel»,«rav»,«rabbi-shimon-b-lakish»] at a b
  contradiction

theorem uniqueExamples (x : Person) :
    (participant «elisha» = true ∧
     participant «yehoshafat» = true) ∧
    (¬ (cited «rav» x ∧ cited «rabbi-shimon-b-lakish» x)) := by
  refine ⟨by decide, ?_⟩
  simp [cited,«deborah»,«elisha»,«hillel»,«moses»,«rav»,«rabbi-shimon-b-lakish»]
  grind

end Talmud.ParallelLoss
