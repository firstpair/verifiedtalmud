import VerifiedTalmud.Catalog
/-! 34b:3. A person does not choose a bad portion for himself; had the sending of the spies been God’s own choice, it would have chosen what turned out badly. The first flag marks a divine choice, the second a bad outcome. “It was good in my eyes” means in Moses’ eyes and not in the eyes of the Omnipresent. The flags mark approval by Moses and by God. -/
namespace Talmud.SendYouAtYourOwnDiscretion
open Catalog

def words : List String := ["(במדבר", "יג,", "ב)", "שלח", "לך", "אנשים", "אמר", "ריש", "לקיש", "שלח", "לך", "מדעתך", "וכי", "אדם", "זה", "בורר", "חלק", "רע", "לעצמו", "והיינו", "דכתיב", "(דברים", "א,", "כג)", "וייטב", "בעיני", "הדבר", "אמר", "ריש", "לקיש", "בעיני", "ולא", "בעיניו", "של", "מקום"]

abbrev consistent (divineChoice badPortion : Bool) : Bool := !(divineChoice && badPortion)
abbrev approvedBy (mosesEyes godsEyes : Bool) : List String := (if mosesEyes then ["Moses"] else []) ++ (if godsEyes then ["God"] else [])

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 3 = ["אמר", "ריש", "לקיש"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 7 = ["וכי", "אדם", "זה", "בורר", "חלק", "רע", "לעצמו"]) ∧
    (consistent true true = false ∧ consistent false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 30).take 5 = ["בעיני", "ולא", "בעיניו", "של", "מקום"]) ∧
    (approvedBy true false = ["Moses"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SendYouAtYourOwnDiscretion
