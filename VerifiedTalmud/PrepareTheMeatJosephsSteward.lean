import VerifiedTalmud.Catalog
/-! 91a:21. Rabbi Yosei son of Rabbi Ḥanina reads “slaughter” as an instruction to expose the place of slaughter before the brothers, so they would see the animals were properly slaughtered. “Prepare” means to remove the sciatic nerve before them, according to the view that the sciatic nerve was forbidden to the descendants of Noah; on the other view there was no need. -/
namespace Talmud.PrepareTheMeatJosephsSteward
open Catalog

def words : List String := ["ואמר", "רבי", "יוסי", "ברבי", "חנינא", "מאי", "דכתיב", "(בראשית", "מג,", "טז)", "וטבוח", "טבח", "והכן", "פרע", "להן", "בית", "השחיטה", "והכן", "טול", "גיד", "הנשה", "בפניהם", "כמ\"ד", "גיד", "הנשה", "נאסר", "לבני", "נח"]

abbrev nerveRemovedBeforeThem (forbiddenToNoahides : Bool) : Bool := forbiddenToNoahides

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 2).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 13).take 4 = ["פרע", "להן", "בית", "השחיטה"]) ∧
    (nerveRemovedBeforeThem true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 22).take 6 = ["כמ\"ד", "גיד", "הנשה", "נאסר", "לבני", "נח"]) ∧
    (nerveRemovedBeforeThem false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrepareTheMeatJosephsSteward
