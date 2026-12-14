import VerifiedTalmud.Catalog
/-! 109a:16–17. Take the figure three hundred as stated. The owner of one ox herds one day and a person with none herds two. -/
namespace Talmud.TunnelsAndGrazingTurns
open Catalog

def paragraph16 : List String := ["דרש", "ר'", "יוסי", "בציפורי", "אחתרין", "ההיא", "ליליא", "תלת", "מאה", "מחתרתא", "בציפורי", "אתו", "וקא", "מצערי", "ליה", "אמרו", "ליה", "יהבית", "אורחיה", "לגנבי", "אמר", "להו", "מי", "הוה", "ידענא", "דאתו", "גנבי", "כי", "קא", "נח", "נפשיה", "דרבי", "יוסי", "שפעי", "מרזבי", "דציפורי", "דמא"]
def paragraph17 : List String := ["אמרי", "דאית", "ליה", "חד", "תורא", "מרעי", "חד", "יומא", "דלית", "ליה", "לירעי", "תרי", "יומי", "ההוא", "יתמא", "בר", "ארמלתא", "הבו", "ליה", "תורי", "למרעיה", "אזל", "שקלינהו", "וקטלינהו", "אמר", "להו"]

def words : List String := paragraph16 ++ paragraph17


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 1 = ["יוסי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 4 = ["תלת", "מאה", "מחתרתא", "בציפורי"]) ∧
    (n = 300 → 100 < n ∧ n = 3*100) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (own none : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 38).take 12 = ["דאית", "ליה", "חד", "תורא", "מרעי", "חד", "יומא", "דלית", "ליה", "לירעי", "תרי", "יומי"]) ∧
    (own = 1 → none = 2 → own < none ∧ none = 2*own) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TunnelsAndGrazingTurns
