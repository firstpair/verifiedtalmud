import VerifiedTalmud.Catalog
/-! 93b:14. The figurative interpretation associates the righteous with the defeat of idolatry. The second field records that interpretation. Both descriptions are affirmed together in the response to the objection. -/
namespace Talmud.TwoReadingsOfSarisimTogether
open Catalog

def words : List String := ["בשלמא", "למאן", "דאמר", "שנסתרסה", "ע\"ז", "בימיהם", "היינו", "דכתיב", "(ישעיהו", "נו,", "ד)", "כה", "אמר", "ה'", "לסריסים", "אשר", "ישמרו", "את", "שבתותי", "וגו'", "אלא", "למאן", "דאמר", "סריסים", "ממש", "משתעי", "קרא", "בגנותא", "דצדיקי", "הא", "והא", "הוה", "בהו"]

abbrev readings464 (literal figurative : Bool) := (literal,figurative)

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 8).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «isaiah» = true ∧
     (words.drop 3).take 3 = ["שנסתרסה", "ע\"ז", "בימיהם"] ∧
     (words.drop 14).take 5 = ["לסריסים", "אשר", "ישמרו", "את", "שבתותי"]) ∧
    ((readings464 false true).2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 20).take 5 = ["אלא", "למאן", "דאמר", "סריסים", "ממש"] ∧
     (words.drop 29).take 4 = ["הא", "והא", "הוה", "בהו"]) ∧
    (readings464 true f = (true,true) ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoReadingsOfSarisimTogether
