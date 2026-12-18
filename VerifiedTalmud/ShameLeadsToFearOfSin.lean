import VerifiedTalmud.Catalog
/-! 20a:12. Shame; the flag says whether a person feels shame. One who feels shame does not sin quickly. -/
namespace Talmud.ShameLeadsToFearOfSin
open Catalog

def words : List String := ["תניא", "בעבור", "תהיה", "יראתו", "על", "פניכם", "זו", "בושה", "לבלתי", "תחטאו", "מלמד", "שהבושה", "מביאה", "לידי", "יראת", "חטא", "מיכן", "אמרו", "סימן", "יפה", "באדם", "שהוא", "ביישן", "אחרים", "אומרים", "כל", "אדם", "המתבייש", "לא", "במהרה", "הוא", "חוטא", "ומי", "שאין", "לו", "בושת", "פנים", "בידוע", "שלא", "עמדו", "אבותיו", "על", "הר", "סיני"]

abbrev sinsQuickly3018 (ashamed : Bool) : Bool := !ashamed

theorem textualCase  :
    ((words.drop 0).take 8 = ["תניא", "בעבור", "תהיה", "יראתו", "על", "פניכם", "זו", "בושה"]) ∧
    (sinsQuickly3018 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 9 = ["אחרים", "אומרים", "כל", "אדם", "המתבייש", "לא", "במהרה", "הוא", "חוטא"]) ∧
    (sinsQuickly3018 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShameLeadsToFearOfSin
