import VerifiedTalmud.Catalog
/-! Jerusalem Talmud Yoma 5:1:3,5. Compare the words naming Yose
and encode the two conditional answers to Joshua ben Levi’s question.
Keep four answers in order: another may enter, another may scoop,
a personal measure is made, any hands may serve. The text does not
resolve the initial question. English here means the unrevised witness. -/
namespace Talmud.IncenseHands
open Catalog

def firstName : List String := ["יוֹסֶי", "בֶּן", "חֲנִינָה"]
def secondName : List String := ["יוֹסֶי", "בֶּן", "חֲנִינָה"]
def alternative : List String := ["יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]
def positiveClause : List String := ["אִין", "תֵּימַר.", "חָפְנַיִם", "עָשׂוּ", "אוֹתָן", "כִּכְלִי", "שָׁרֵת", "לַקּוֹדֶּשׁ."]
def negativeClause : List String := ["אִין", "תֵּימַר.", "חָפְנַיִם", "לֹא", "עָשׂוּ", "אוֹתָן", "כִּכְלִי", "שָׁרֵת", "לַקּוֹדֶּשׁ."]

def answers (questioner : Person) (vessel : Bool) (enter scoop measure anyHands : Bool) :=
  questioner = «rabbi-yehoshua-b-levi» ∧
  if vessel then enter = false ∧ scoop = false ∧ measure = true ∧ anyHands = false
  else enter = true ∧ scoop = true ∧ measure = false ∧ anyHands = true
theorem repeated : firstName = secondName ∧ firstName ≠ alternative := by decide
theorem negative : positiveClause.length + 1 = negativeClause.length ∧
    negativeClause.eraseIdx 3 = positiveClause := by decide
theorem recover (v e s m a : Bool) (h : answers «rabbi-yehoshua-b-levi» v e s m a) :
    v = m ∧ e = !m ∧ s = e ∧ a = e := by
  cases v <;> simp [answers] at h <;> simp [h.1,h.2.1,h.2.2.1,h.2.2.2]
theorem cannotMix (v e s a : Bool) : ¬answers «rabbi-yehoshua-b-levi» v e s e a := by
  intro h
  have t := (recover v e s e a h).2.1
  cases e <;> contradiction
theorem editorial (v e s m a : Bool) (h : answers «rabbi-yehoshua-b-levi» v e s m a) :
    answers «rabbi-yehoshua-b-levi» v e s (!m) (!a) ↔ False := by
  constructor
  · intro t
    have p := (recover v e s m a h).1.symm.trans (recover v e s (!m) (!a) t).1
    cases m <;> contradiction
  · exact False.elim

end Talmud.IncenseHands
