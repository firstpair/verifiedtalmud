import VerifiedTalmud.Catalog
/-! 49b:12. Charity and justice appear in the same order in the teaching and the verse about the earth being full of kindness. Three psalms support the argument. The second stresses rarity and the last explicitly singles out those who fear God. -/
namespace Talmud.CharityJusticeAndTheThreePsalms
open Catalog

def words : List String := ["וא\"ר", "אלעזר", "כל", "העושה", "צדקה", "ומשפט", "כאילו", "מילא", "כל", "העולם", "כולו", "חסד", "שנאמר", "(תהלים", "לג,", "ה)", "אוהב", "צדקה", "ומשפט", "חסד", "ה'", "מלאה", "הארץ", "שמא", "תאמר", "כל", "הבא", "לקפוץ", "קופץ", "ת\"ל", "(תהלים", "לו,", "ח)", "מה", "יקר", "חסדך", "אלהים", "(חסד", "ה'", "מלאה", "הארץ)", "וגו'", "יכול", "אף", "ירא", "שמים", "כן", "ת\"ל", "(תהלים", "קג,", "יז)", "וחסד", "ה'", "מעולם", "ועד", "עולם", "על", "יראיו"]

abbrev act291 := (words.drop 4).take 2
abbrev psalm291 := (words.drop 17).take 2
abbrev citations291 := words.filter (fun w => w == "(תהלים")

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 2).take 4 = ["כל", "העושה", "צדקה", "ומשפט"] ∧
     (words.drop 16).take 3 = ["אוהב", "צדקה", "ומשפט"]) ∧
    (act291 = ["צדקה","ומשפט"] ∧ psalm291 = act291) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 33).take 4 = ["מה", "יקר", "חסדך", "אלהים"] ∧
     (words.drop 51).take 7 = ["וחסד", "ה'", "מעולם", "ועד", "עולם", "על", "יראיו"]) ∧
    (citations291.length = 3 ∧ words.getLast? = some "יראיו") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CharityJusticeAndTheThreePsalms
