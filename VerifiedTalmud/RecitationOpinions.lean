import VerifiedTalmud.Catalog
/-! 25a:3. Two positions and the explanation of the first. -/
namespace Talmud.RecitationOpinions
open Catalog

def words : List String := ["אתמר", "צואה", "על", "בשרו", "או", "ידו", "מונחת", "בבית", "הכסא", "רב", "הונא", "אמר", "מותר", "לקרות", "ק\"ש", "רב", "חסדא", "אמר", "אסור", "לקרות", "ק\"ש", "אמר", "רבא", "מ\"ט", "דרב", "הונא", "דכתיב", "(תהלים", "קנ,", "ו)", "כל", "הנשמה", "תהלל", "יה"]

def ruling (p : Person) := if p = «rav-huna» then (words.drop 12).take 3 else if p = «rav-chisda» then (words.drop 18).take 3 else []
def support (p q : Person) := if (p,q) = («rava»,«rav-huna») then words.drop 30 else []
theorem polarity : (ruling «rav-huna»).tail = (ruling «rav-chisda»).tail ∧ (ruling «rav-huna»).head? = some "מותר" ∧
    (ruling «rav-chisda»).head? = some "אסור" := by decide
theorem explanation : support «rava» «rav-huna» = ["כל","הנשמה","תהלל","יה"] ∧ support «rava» «rav-chisda» = [] := by decide

end Talmud.RecitationOpinions
