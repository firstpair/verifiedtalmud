import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12b:20–21. The list has fringes, the exodus, the yoke of commandments, and three kinds of improper thought. That is six items although the text says five. Three items are explicit in the verses, and the passage asks for the source of the rest of the six. -/
namespace Talmud.FiveThingsInTheFringesPortion
open Catalog

def paragraph20 : List String := ["א\"ר", "יהודה", "בר", "חביבא", "מפני", "שיש", "בה", "חמשה", "דברים", "מצות", "ציצית", "יציאת", "מצרים", "עול", "מצות", "ודעת", "מינים", "הרהור", "עבירה", "והרהור", "ע\"ז"]
def paragraph21 : List String := ["בשלמא", "הני", "תלת", "מפרשן", "עול", "מצות", "דכתיב", "(במדבר", "טו,", "לט)", "וראיתם", "אותו", "וזכרתם", "את", "כל", "מצות", "ה'", "ציצית", "דכתיב", "ועשו", "להם", "ציצית", "וגו'", "יציאת", "מצרים", "דכתיב", "אשר", "הוצאתי", "וגו'", "אלא", "דעת", "מינים", "הרהור", "עבירה", "והרהור", "ע\"ז", "מנלן"]

def words : List String := paragraph20 ++ paragraph21


def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-haviva» then decide ((words.drop 1).take 3 = ["יהודה", "בר", "חביבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-yehudah-b-haviva» = true ∧
     (words.drop 4).take 5 = ["מפני", "שיש", "בה", "חמשה", "דברים"]) ∧
    (a = 3 → b = 3 → a + b = 6 ∧ 5 < a + b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (total explicit : Nat) :
    (inPassage «rav-yehudah-b-haviva» = true ∧
     (words.drop 21).take 4 = ["בשלמא", "הני", "תלת", "מפרשן"]) ∧
    (total = 6 → explicit = 3 → total - explicit = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiveThingsInTheFringesPortion
