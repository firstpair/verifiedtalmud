import VerifiedTalmud.Catalog
/-! 10a:18–19. The first flag says the designation is made on the eve, the second that he may move birds and leave them, handling what is unfit. On the Festival such handling makes the statement insufficient. Saying “this one and that one I will take” suffices when made on the eve of the Festival. -/
namespace Talmud.DesignatingDovesOnTheEve
open Catalog

def paragraph18 : List String := ["רבא", "אמר", "לעולם", "למפרע", "והכא", "היינו", "טעמא", "דלמא", "מטלטל", "ושביק", "מטלטל", "ושביק", "וקא", "מטלטל", "מידי", "דלא", "חזי", "ליה"]
def paragraph19 : List String := ["והא", "אמרת", "בעומד", "ואומר", "זה", "וזה", "אני", "נוטל", "סגיא", "הני", "מילי", "מערב", "יום", "טוב"]

def words : List String := paragraph18 ++ paragraph19
abbrev statementSuffices (onEve handlesUnfit : Bool) : Bool := onEve || !handlesUnfit

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 3 = ["דלמא", "מטלטל", "ושביק"]) ∧
    (statementSuffices false h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 27).take 5 = ["הני", "מילי", "מערב", "יום", "טוב"]) ∧
    (statementSuffices true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DesignatingDovesOnTheEve
