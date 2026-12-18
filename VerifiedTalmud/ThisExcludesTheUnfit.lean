import VerifiedTalmud.Catalog
/-! 27b:6. Nine unfit animals. “This.” -/
namespace Talmud.ThisExcludesTheUnfit
open Catalog

def words : List String := ["יכול", "שאני", "מרבה", "אף", "הרובע", "והנרבע", "והמוקצה", "והנעבד", "והאתנן", "והמחיר", "והכלאים", "והטריפה", "ויוצא", "דופן", "ת\"ל", "זאת"]

abbrev excluded2851 : List String := ["copulated","bestiality","set aside","worshipped","harlot’s hire","dog’s price","diverse kinds","tereifa","caesarean"]

theorem textualCase  :
    ((words.drop 0).take 6 = ["יכול", "שאני", "מרבה", "אף", "הרובע", "והנרבע"]) ∧
    (excluded2851.length = 9) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 2 = ["ת\"ל", "זאת"]) ∧
    (excluded2851.head? = some "copulated") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThisExcludesTheUnfit
