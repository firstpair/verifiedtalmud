import VerifiedTalmud.Catalog
/-! 7a:17. Rest here means refraining from work. Missing even one of the three observances defeats this proposed conjunction. Its inclusive reading allows the extreme case with none of the three observances. The comparison with the earlier Sifra teaching is left as a difficulty. -/
namespace Talmud.TheUnqualifiedAtonementBaraita
open Catalog

def words : List String := ["ורמינהי", "יכול", "לא", "יהא", "יום", "הכפורים", "מכפר", "אלא", "על", "שנתענה", "בו", "ולא", "עשה", "בו", "מלאכה", "וקראו", "מקרא", "קודש", "לא", "נתענה", "בו", "ועשה", "בו", "מלאכה", "ולא", "קראו", "מקרא", "קודש", "יכול", "לא", "יהא", "יום", "כיפורים", "מכפר", "ת\"ל", "(ויקרא", "כג,", "כז)", "יוה\"כ", "הוא", "מ\"מ", "ותרוייהו", "סתם", "סיפרא", "הוא", "קשיין", "אהדדי"]

abbrev narrow155 (fast rest proclaim : Bool) := fast && rest && proclaim

theorem textualCase (f r p : Bool) :
    ((words.drop 9).take 9 = ["שנתענה", "בו", "ולא", "עשה", "בו", "מלאכה", "וקראו", "מקרא", "קודש"]) ∧
    (narrow155 f r p = false ↔ f = false ∨ r = false ∨ p = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> cases p <;> decide

theorem consequence  :
    ((words.drop 18).take 10 = ["לא", "נתענה", "בו", "ועשה", "בו", "מלאכה", "ולא", "קראו", "מקרא", "קודש"] ∧
     (words.drop 38).take 3 = ["יוה\"כ", "הוא", "מ\"מ"] ∧
     (words.drop 45).take 2 = ["קשיין", "אהדדי"]) ∧
    (narrow155 false false false ≠ true ∧ narrow155 true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheUnqualifiedAtonementBaraita
