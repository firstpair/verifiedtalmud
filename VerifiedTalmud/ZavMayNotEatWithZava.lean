import VerifiedTalmud.Catalog
/-! 13a:2. The decree was not that the pure not eat with the impure, but that a zav not eat with his wife the zava, lest it lead to transgression. The first flag is that the two are spouses; the second a separatist eating with an am ha’aretz. A zav who is a Pharisee may not eat with a zav who is an am ha’aretz, lest he draw him to his ways; otherwise eating is not barred. -/
namespace Talmud.ZavMayNotEatWithZava
open Catalog

def words : List String := ["כיוצא", "בו", "לא", "יאכל", "הזב:", "תניא", "ר\"ש", "בן", "אלעזר", "אומר", "בוא", "וראה", "עד", "היכן", "פרצה", "טהרה", "בישראל", "שלא", "שנינו", "לא", "יאכל", "הטהור", "עם", "הטמאה", "אלא", "לא", "יאכל", "הזב", "עם", "הזבה", "מפני", "הרגל", "עבירה", "כיוצא", "בו", "לא", "יאכל", "זב", "פרוש", "עם", "זב", "עם", "הארץ", "שמא", "ירגילנו", "אצלו"]

abbrev barred (spouses withIgnorant : Bool) := spouses || withIgnorant

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 6).take 4 = ["ר\"ש", "בן", "אלעזר", "אומר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 25).take 8 = ["לא", "יאכל", "הזב", "עם", "הזבה", "מפני", "הרגל", "עבירה"]) ∧
    (barred true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 35).take 11 = ["לא", "יאכל", "זב", "פרוש", "עם", "זב", "עם", "הארץ", "שמא", "ירגילנו", "אצלו"]) ∧
    (barred s true = true ∧ barred false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ZavMayNotEatWithZava
