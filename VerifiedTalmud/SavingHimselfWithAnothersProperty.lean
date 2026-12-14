import VerifiedTalmud.Catalog
/-! 60b:18–19. The first flag marks saving oneself with another’s property, the second a king. Saving oneself with one’s own property raises no question. It is forbidden to save oneself with another’s property, but a king may break through to make himself a road and none may protest. -/
namespace Talmud.SavingHimselfWithAnothersProperty
open Catalog

def paragraph18 : List String := ["רב", "הונא", "אמר", "גדישים", "דשעורים", "דישראל", "הוו", "דהוו", "מטמרי", "פלשתים", "בהו", "וקא", "מיבעיא", "ליה", "מהו", "להציל", "עצמו", "בממון", "חבירו"]
def paragraph19 : List String := ["שלחו", "ליה", "אסור", "להציל", "עצמו", "בממון", "חבירו", "אבל", "אתה", "מלך", "אתה", "[ומלך]", "פורץ", "לעשות", "לו", "דרך", "ואין", "מוחין", "בידו"]

def words : List String := paragraph18 ++ paragraph19
abbrev maySave (withAnothersProperty isKing : Bool) := !withAnothersProperty || isKing

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 3 = ["רב", "הונא", "אמר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 14).take 5 = ["מהו", "להציל", "עצמו", "בממון", "חבירו"]) ∧
    (maySave false k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 21).take 5 = ["אסור", "להציל", "עצמו", "בממון", "חבירו"]) ∧
    (maySave true false = false ∧ maySave w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SavingHimselfWithAnothersProperty
