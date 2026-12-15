import VerifiedTalmud.Catalog
/-! 18a:6–7. Impurity on the Festival is uncommon, and the Sages did not decree about the uncommon. Flags: a common case; similarity to the forbidden case. A vessel defiled by a primary source may not be immersed on the Festival; one defiled by a derivative may. The Hebrew says only “he objected to him”; the English supplies Abaye and Rabba from the context. -/
namespace Talmud.ImpurityOnTheFestivalIsRare
open Catalog

def paragraph6 : List String := ["איתיביה", "כלי", "שנטמא", "מעיו\"ט", "אין", "מטבילין", "אותו", "ביו\"ט", "ביו\"ט", "מטבילין", "אותו", "ביום", "טוב", "ואם", "איתא", "נגזור", "דיום", "טוב", "אטו", "דערב", "יום", "טוב", "טומאה", "ביום", "טוב", "מלתא", "דלא", "שכיחא", "היא", "ומלתא", "דלא", "שכיחא", "לא", "גזרו", "בה", "רבנן"]
def paragraph7 : List String := ["איתיביה", "כלי", "שנטמא", "באב", "הטומאה", "אין", "מטבילין", "אותו", "ביום", "טוב", "בולד", "הטומאה", "מטבילין", "אותו", "ביום", "טוב", "ואם", "איתא", "נגזור", "הא", "אטו", "הא"]

def words : List String := paragraph6 ++ paragraph7
abbrev decreed (common similar : Bool) : Bool := common && similar
abbrev mayImmerse (primary onFestival : Bool) : Bool := !primary

theorem textualCase  :
    ((words.drop 22).take 7 = ["טומאה", "ביום", "טוב", "מלתא", "דלא", "שכיחא", "היא"]) ∧
    (decreed false true = false ∧ decreed true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 9 = ["כלי", "שנטמא", "באב", "הטומאה", "אין", "מטבילין", "אותו", "ביום", "טוב"]) ∧
    (mayImmerse true true = false ∧ mayImmerse false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpurityOnTheFestivalIsRare
