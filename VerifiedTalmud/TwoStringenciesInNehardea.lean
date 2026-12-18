import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6b:10–11. The first flag is Rav’s view that a bent alley counts as open. The second is the ruling Shmuel follows, which requires doors for an open alley. Rav treats the alley as open but does not follow the stricter ruling, and Shmuel follows it but treats the alley as closed. -/
namespace Talmud.TwoStringenciesInNehardea
open Catalog

def paragraph10 : List String := ["ההוא", "מבוי", "עקום", "דהוה", "בנהרדעא", "רמי", "עליה", "חומריה", "דרב", "וחומריה", "דשמואל", "ואצרכוהו", "דלתות", "חומריה", "דרב", "דאמר", "תורתו", "כמפולש", "והאמר", "רב", "הלכה", "כת\"ק"]
def paragraph11 : List String := ["כשמואל", "דאמר", "הלכה", "כחנניה", "והאמר", "שמואל", "תורתו", "כסתום", "כרב", "דאמר", "תורתו", "כמפולש"]

def words : List String := paragraph10 ++ paragraph11
abbrev needsDoors (treatedAsOpen followsHananya : Bool) := treatedAsOpen && followsHananya

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 1 = ["דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["דשמואל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «hananyah» then decide ((paragraph11.drop 3).take 1 = ["כחנניה"]) else
  false

theorem textualCase (a h : Bool) :
    (participant «hananyah» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 8 = ["רמי", "עליה", "חומריה", "דרב", "וחומריה", "דשמואל", "ואצרכוהו", "דלתות"]) ∧
    (needsDoors a h = true ↔ a = true ∧ h = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> decide

theorem consequence (x : Bool) :
    (participant «hananyah» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 26).take 4 = ["והאמר", "שמואל", "תורתו", "כסתום"] ∧
     (words.drop 30).take 4 = ["כרב", "דאמר", "תורתו", "כמפולש"]) ∧
    (needsDoors true false = false ∧ needsDoors false x = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.TwoStringenciesInNehardea
