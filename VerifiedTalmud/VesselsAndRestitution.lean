import VerifiedTalmud.Catalog
/-! 72a:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.VesselsAndRestitution
open Catalog

def words : List String := ["אמר", "רב", "הבא", "במחתרת", "ונטל", "כלים", "ויצא", "פטור", "מאי", "טעמא", "בדמים", "קננהו", "אמר", "רבא", "מסתברא", "מילתיה", "דרב", "בששיבר", "דליתנהו", "אבל", "נטל", "לא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav» then atWords ["רב"] else
  if p = «rava» then atWords ["רבא"] else
  []

theorem initial :
    witness «rav» = [1] ∧
    atWords ["ונטל", "כלים", "ויצא", "פטור"] = [4] ∧
    atWords ["בדמים", "קננהו"] = [10] := by decide

theorem response :
    witness «rav» = [1] ∧
    witness «rava» = [13] ∧
    atWords ["מסתברא", "מילתיה", "דרב"] = [14] ∧
    atWords ["בששיבר", "דליתנהו"] = [17] ∧
    atWords ["אבל", "נטל", "לא"] = [19] := by decide

end Talmud.VesselsAndRestitution
