import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 25b:2–3. The flags mark a palm or cedar and that the tree belongs to another of the cedar species. For palms and cedars the buyer digs and uproots, since their stumps do not regrow. Rabba bar Huna counts ten species of cedar; the baraita speaks of other species, so for the regrowing cedar the uprooting rule does not apply. -/
namespace Talmud.CedarsThatDoNotRegrow
open Catalog

def paragraph2 : List String := ["וארז", "גזעו", "מחליף", "והתניא", "הלוקח", "אילן", "מחבירו", "לקוץ", "מגביהו", "מן", "הקרקע", "טפח", "וקוצץ", "בסדן", "השקמה", "שני", "טפחים", "בבתולת", "השקמה", "שלשה", "טפחים", "בקנים", "ובגפנים", "מן", "הפקק", "ולמעלה", "בדקלים", "ובארזים", "חופר", "למטה", "ומשריש", "לפי", "שאין", "גזעו", "מחליף"]
def paragraph3 : List String := ["הכא", "במאי", "עסקינן", "בשאר", "מיני", "ארזים", "כדרבה", "בר", "הונא", "דאמר", "רבה", "בר", "הונא", "עשרה", "מיני", "ארזים", "הן", "שנאמר", "(ישעיהו", "מא,", "יט)", "אתן", "במדבר", "ארז", "שיטה", "והדס", "וגו'"]

def words : List String := paragraph2 ++ paragraph3
abbrev mustUproot (cedarOrPalm anotherCedarSpecies : Bool) : Bool := cedarOrPalm && !anotherCedarSpecies


def participant (p : Person) : Bool :=
  if p = «rabba-bar-huna-cedars» then decide ((paragraph3.drop 9).take 4 = ["דאמר", "רבה", "בר", "הונא"]) else
  if p = «isaiah» then decide ((paragraph3.drop 18).take 3 = ["(ישעיהו", "מא,", "יט)"]) else
  false

theorem textualCase (o : Bool) :
    (participant «rabba-bar-huna-cedars» = true ∧
     participant «isaiah» = true) ∧
    (((words.drop 26).take 5 = ["בדקלים", "ובארזים", "חופר", "למטה", "ומשריש"]) ∧
    (mustUproot true false = true ∧ mustUproot false o = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (c : Bool) :
    (participant «rabba-bar-huna-cedars» = true ∧
     participant «isaiah» = true) ∧
    (((words.drop 48).take 4 = ["עשרה", "מיני", "ארזים", "הן"]) ∧
    (mustUproot c true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CedarsThatDoNotRegrow
