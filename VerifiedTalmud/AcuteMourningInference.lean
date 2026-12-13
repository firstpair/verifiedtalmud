import VerifiedTalmud.Catalog
/-! 16b:13. Rava’s proposed exception for communal offerings. -/
namespace Talmud.AcuteMourningInference
open Catalog

def words : List String := ["אונן", "פסול:", "אמר", "רבא", "לא", "שנו", "אלא", "בקרבן", "יחיד", "אבל", "בקרבן", "צבור", "מרצה", "קל", "וחומר", "מטומאה"]

def verdict (p0 : Person) (communal : Bool) :=
  if p0 = «rava» then words[if communal then 12 else 1]? else none
theorem casesInText : verdict «rava» true = some "מרצה" ∧ verdict «rava» false = some "פסול:" ∧
    words[7]? = words[10]? ∧ words.drop 13 = ["קל","וחומר","מטומאה"] := by decide
theorem recover (communal : Bool) :
    (verdict «rava» communal = some "מרצה" ↔ communal = true) ∧
    (verdict «rava» communal = some "פסול:" ↔ communal = false) := by
  cases communal <;> decide

end Talmud.AcuteMourningInference
