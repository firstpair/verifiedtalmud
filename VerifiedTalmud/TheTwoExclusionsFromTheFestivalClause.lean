import VerifiedTalmud.Catalog
/-! 121a:1. The first speaker, Rabbi Yose HaGelili on 120b, contrasts the festivals with the Sabbath of Creation. Ben Azzai retains both the festival affirmation and the negative predicate while substituting dissolution of vows as the excluded subject. -/
namespace Talmud.TheTwoExclusionsFromTheFestivalClause
open Catalog

def words : List String := ["מועדי", "ה'", "נאמרו", "שבת", "בראשית", "לא", "נאמרה", "בן", "עזאי", "אומר", "מועדי", "ה'", "נאמרו", "הפרת", "נדרים", "לא", "נאמרה"]

abbrev clauses485 := (words.take 7, words.drop 10)

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 7).take 2 = ["בן", "עזאי"]) else
  false

theorem textualCase  :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 0).take 7 = ["מועדי", "ה'", "נאמרו", "שבת", "בראשית", "לא", "נאמרה"]) ∧
    (clauses485.1.take 3 = ["מועדי","ה'","נאמרו"] ∧ clauses485.1.drop 3 = ["שבת","בראשית","לא","נאמרה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 7).take 10 = ["בן", "עזאי", "אומר", "מועדי", "ה'", "נאמרו", "הפרת", "נדרים", "לא", "נאמרה"]) ∧
    (clauses485.2 = clauses485.1.take 3 ++ ["הפרת","נדרים"] ++ clauses485.1.drop 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoExclusionsFromTheFestivalClause
