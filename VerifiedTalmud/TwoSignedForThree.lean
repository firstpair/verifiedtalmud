import VerifiedTalmud.Catalog
/-! 30a:2–3. The first flag marks that only two signed, the second that the deed calls itself a court. Without that wording one suspects an erring court. If the deed says “we, the court”, nothing more is needed. -/
namespace Talmud.TwoSignedForThree
open Catalog

def paragraph2 : List String := ["סבר", "רבינא", "למימר", "היינו", "דריש", "לקיש", "א\"ל", "רב", "נתן", "בר", "אמי", "הכי", "אמרינן", "משמיה", "דרבא", "כל", "כי", "האי", "גוונא", "חיישינן", "לב\"ד", "טועין"]
def paragraph3 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "אי", "כתב", "בה", "בי", "דינא", "תו", "לא", "צריך"]

def words : List String := paragraph2 ++ paragraph3
abbrev fearErringCourt (onlyTwoSigned writtenAsCourt : Bool) := onlyTwoSigned && !writtenAsCourt

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["סבר", "רבינא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 3 = ["היינו", "דריש", "לקיש"]) else
  if p = «rabbi-natan-bar-ami» then decide ((words.drop 7).take 4 = ["רב", "נתן", "בר", "אמי"]) else
  if p = «rava» then decide ((words.drop 13).take 2 = ["משמיה", "דרבא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 23).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-natan-bar-ami» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 15).take 7 = ["כל", "כי", "האי", "גוונא", "חיישינן", "לב\"ד", "טועין"]) ∧
    (fearErringCourt true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-natan-bar-ami» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 27).take 8 = ["אי", "כתב", "בה", "בי", "דינא", "תו", "לא", "צריך"]) ∧
    (fearErringCourt s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoSignedForThree
