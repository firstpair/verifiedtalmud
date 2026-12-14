import VerifiedTalmud.Catalog
/-! 5a:14–15. A true flag stands for the special case under discussion. Each question in this series ends unresolved. Apply the rate of fifty shekels for each area sown with a ḥomer of barley. Rav Ashi asks whether this rate or the market value applies, and the question stands. -/
namespace Talmud.AncestralFieldForAltar
open Catalog

def paragraph14 : List String := ["לא", "אשכחן", "בערכין", "דאין", "נידון", "בהשג", "יד", "או", "דלמא", "לא", "אשכחן", "לגבי", "מזבח", "דמיפריק", "אלא", "בשויו", "תיקו"]
def paragraph15 : List String := ["בעי", "רב", "אשי", "הקדיש", "שדה", "אחוזה", "לגבי", "מזבח", "מהו", "מי", "אמרינן", "לא", "אשכחן", "שדה", "אחוזה", "דמיפרקא", "אלא", "בית", "זרע", "חומר", "שעורים", "בחמשים", "שקל", "כסף", "או", "דלמא", "לא", "אשכחן", "לגבי", "מזבח", "דמיפריק", "אלא", "בשויו", "תיקו:"]

def words : List String := paragraph14 ++ paragraph15
abbrev fixedRate (altar : Bool) := !altar

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 19).take 1 = ["אשי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 7 = ["לא", "אשכחן", "בערכין", "דאין", "נידון", "בהשג", "יד"]) ∧
    (fixedRate a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (v k : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 34).take 7 = ["בית", "זרע", "חומר", "שעורים", "בחמשים", "שקל", "כסף"]) ∧
    (v = k * 50 → k = 2 → v = 100) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AncestralFieldForAltar
