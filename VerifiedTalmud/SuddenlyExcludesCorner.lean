import VerifiedTalmud.Catalog
/-! 7b:6. Excludes corner. The flag says whether an enemy. -/
namespace Talmud.SuddenlyExcludesCorner
open Catalog

def words : List String := ["ת\"ר", "(במדבר", "לה,", "כב)", "אם", "בפתע", "פרט", "לקרן", "זוית", "בלא", "איבה", "פרט", "לשונא", "הדפו", "שדחפו", "בגופו", "או", "השליך", "עליו", "להביא", "ירידה", "שהיא", "צורך", "עליה", "בלא", "צדיה", "פרט", "למתכוין", "לצד", "זה", "והלכה", "לה", "לצד", "אחר"]

abbrev exiled4518 (enemy : Bool) : Bool := !enemy

theorem textualCase  :
    ((words.drop 4).take 5 = ["אם", "בפתע", "פרט", "לקרן", "זוית"]) ∧
    (exiled4518 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["בלא", "איבה", "פרט", "לשונא"]) ∧
    (exiled4518 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SuddenlyExcludesCorner
