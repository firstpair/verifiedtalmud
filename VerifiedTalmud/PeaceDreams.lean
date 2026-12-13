import VerifiedTalmud.Catalog
/-! 56b:8. Compare the list Rabbi Ḥanan announces with the sequence of the three explanations. -/
namespace Talmud.PeaceDreams
open Catalog

def words : List String := ["אמר", "רבי", "חנן", "שלש", "שלומות", "הן", "נהר", "צפור", "וקדרה", "נהר", "דכתיב", "(ישעיהו", "סו,", "יב)", "הנני", "נוטה", "אליה", "כנהר", "שלום", "צפור", "דכתיב", "(ישעיהו", "לא,", "ה)", "כצפרים", "עפות", "כן", "יגן", "ה'", "צבאות", "וגו'", "קדרה", "דכתיב", "(שם", "כו)", "ה'", "תשפות", "שלום", "לנו", "אמר", "ר'", "חנינא", "ובקדרה", "שאין", "בה", "בשר", "שנינו"]

def items (p : Person) := if p = «rebbi-hanan» then (words.drop 6).take 3 else []
def glosses (p : Person) := if p = «rebbi-hanan» then [9,19,31].filterMap (fun i => words[i]?) else []
theorem announced : words[3]? = some "שלש" ∧ items «rebbi-hanan» = ["נהר","צפור","וקדרה"] ∧
    (items «rebbi-hanan»).length = (glosses «rebbi-hanan»).length := by decide
theorem order : (items «rebbi-hanan»).map (fun w => if w = "וקדרה" then "קדרה" else w) =
    glosses «rebbi-hanan» ∧ words.drop 42 = ["ובקדרה","שאין","בה","בשר","שנינו"] := by decide

end Talmud.PeaceDreams
