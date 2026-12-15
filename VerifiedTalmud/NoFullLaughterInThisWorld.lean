import VerifiedTalmud.Catalog
/-! 31a:4. One may not fill his mouth with laughter in this world; only when the nations say “the Lord has done great things with these” (Psalms 126:2). The flags mark this world and the nations’ acclaim. Reish Lakish never again filled his mouth with laughter after hearing it from his teacher Rabbi Yoḥanan. The function maps the hearer to his source. -/
namespace Talmud.NoFullLaughterInThisWorld
open Catalog

def words : List String := ["א\"ר", "יוחנן", "משום", "רשב\"י", "אסור", "לאדם", "שימלא", "שחוק", "פיו", "בעולם", "הזה", "שנאמר", "(תהלים", "קכו,", "ב)", "אז", "ימלא", "שחוק", "פינו", "ולשוננו", "רנה", "אימתי", "בזמן", "שיאמרו", "בגוים", "הגדיל", "ה'", "לעשות", "עם", "אלה", "אמרו", "עליו", "על", "ר\"ל", "שמימיו", "לא", "מלא", "שחוק", "פיו", "בעוה\"ז", "מכי", "שמעה", "מר'", "יוחנן", "רביה:"]

abbrev laughterPermitted (thisWorld nationsAcclaim : Bool) : Bool := !thisWorld || nationsAcclaim
abbrev heardFrom (p : Person) : Person := if p = «rabbi-shimon-b-lakish» then «rabbi-yochanan-b-napacha» else p

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["יוחנן", "משום"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 1 = ["רשב\"י"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 33).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 7 = ["אסור", "לאדם", "שימלא", "שחוק", "פיו", "בעולם", "הזה"]) ∧
    (laughterPermitted true false = false ∧ laughterPermitted t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 34).take 5 = ["שמימיו", "לא", "מלא", "שחוק", "פיו"]) ∧
    (heardFrom «rabbi-shimon-b-lakish» = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoFullLaughterInThisWorld
