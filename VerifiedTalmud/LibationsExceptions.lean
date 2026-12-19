import VerifiedTalmud.Catalog
/-! 90b:5–6. The flag says whether among the exceptions. Firstborn, tithe and more. -/
namespace Talmud.LibationsExceptions
open Catalog

def paragraph5 : List String := ["מתני׳", "כל", "קרבנות", "הציבור", "והיחיד", "טעונין", "נסכים", "חוץ", "מן", "הבכור", "והמעשר", "והפסח", "והחטאת", "והאשם", "אלא", "שחטאתו", "של", "מצורע", "ואשמו", "טעונין", "נסכים:"]
def paragraph6 : List String := ["גמ׳", "תנו", "רבנן"]

def words : List String := paragraph5 ++ paragraph6
abbrev libations4331 (exempt : Bool) : Bool := !exempt

theorem textualCase  :
    ((words.drop 1).take 6 = ["כל", "קרבנות", "הציבור", "והיחיד", "טעונין", "נסכים"]) ∧
    (libations4331 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 7 = ["חוץ", "מן", "הבכור", "והמעשר", "והפסח", "והחטאת", "והאשם"]) ∧
    (libations4331 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LibationsExceptions
