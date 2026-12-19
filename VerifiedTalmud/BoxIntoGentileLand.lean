import VerifiedTalmud.Catalog
/-! 55a:4–7. The flag says whether in a box. Impure. -/
namespace Talmud.BoxIntoGentileLand
open Catalog

def paragraph4 : List String := ["אלא", "דכולי", "עלמא", "משום", "אוירא", "ומר", "סבר", "כיון", "דלא", "שכיחא", "לא", "גזרו", "ביה", "רבנן", "ומר", "סבר", "אע\"ג", "דלא", "שכיחא", "גזרו", "ביה", "רבנן"]
def paragraph5 : List String := ["והתניא", "הנכנס", "לארץ", "העמים", "בשידה", "תיבה", "ומגדל", "טהור", "בקרון", "ובספינה", "ובאיסקריא", "טמא"]
def paragraph6 : List String := ["ואיבעית", "אימא", "הכא", "שמא", "יוציא", "ראשו", "ורובו", "לשם", "פליגי"]
def paragraph7 : List String := ["והתניא", "ר'", "יוסי", "בר'", "יהודה", "אומר", "הנכנס", "לארץ", "העמים", "בשידה", "תיבה", "ומגדל", "טהור", "עד", "שיוציא", "לשם", "ראשו", "או", "רובו:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev pure5284 (box : Bool) : Bool := box

theorem textualCase  :
    ((words.drop 26).take 4 = ["בשידה", "תיבה", "ומגדל", "טהור"]) ∧
    (pure5284 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 4 = ["בקרון", "ובספינה", "ובאיסקריא", "טמא"]) ∧
    (pure5284 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoxIntoGentileLand
