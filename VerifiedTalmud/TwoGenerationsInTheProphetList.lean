import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 15a:1. The two plural pronouns resume the eight names in Megillah 14b.12. The English explanation supplies the grouping. -/
namespace Talmud.TwoGenerationsInTheProphetList
open Catalog

def words : List String := ["בשלמא", "אינהו", "מיפרשי", "אלא", "אבהתייהו", "מנלן"]

abbrev sons694 := [«jeremiah»,«barukh-ben-neriah»,«hanamel-son-of-shallum»,«seraiah-son-of-mahseiah»]
abbrev fathers694 := [«chilkiyah»,«neriah-father-of-baruch»,«shallum-father-of-hanamel»,«mahseiah-father-of-seraiah»]

theorem textualCase :
    words.take 3 = ["בשלמא","אינהו","מיפרשי"] ∧
    sons694 = [«jeremiah»,«barukh-ben-neriah»,«hanamel-son-of-shallum»,«seraiah-son-of-mahseiah»] ∧ sons694.Nodup := by
  decide

theorem consequence :
    words.drop 3 = ["אלא","אבהתייהו","מנלן"] ∧
    sons694.zip fathers694 = [(«jeremiah»,«chilkiyah»),(«barukh-ben-neriah»,«neriah-father-of-baruch»),(«hanamel-son-of-shallum»,«shallum-father-of-hanamel»),(«seraiah-son-of-mahseiah»,«mahseiah-father-of-seraiah»)] ∧
    (sons694 ++ fathers694).Nodup := by
  decide

end Talmud.TwoGenerationsInTheProphetList
