import VerifiedTalmud.Catalog
/-! 62b:8–10. The first flag says the offering is an individual’s peace offering, the second that it is a leper’s guilt offering. “It” excludes the leper’s guilt offering from the waving after slaughter that the individual’s peace offerings receive, against the a fortiori argument. The number counts the owners. One of them waves on behalf of all, so five owners need one waver. -/
namespace Talmud.WavingForFiveOwners
open Catalog

def paragraph8 : List String := ["ויהא", "אשם", "מצורע", "טעון", "תנופה", "שחוט", "מקל", "וחומר", "מה", "זבחי", "שלמי", "יחיד", "שאין", "טעונין", "תנופה", "חיים", "טעונין", "תנופה", "שחוטין", "אשם", "מצורע", "שטעון", "תנופה", "חי", "אינו", "דין", "שטעון", "תנופה", "שחוט"]
def paragraph9 : List String := ["מיעט", "רחמנא", "גבי", "זבחי", "שלמי", "יחיד", "אותו", "אותו", "למעוטי", "אשם", "מצורע"]
def paragraph10 : List String := ["תנו", "רבנן", "חמשה", "שהביאו", "קרבן", "אחד", "אחד", "מניף", "על", "ידי", "כולם", "והאשה", "כהן", "מניף", "על", "ידה", "וכן", "השולח", "קרבנותיו", "ממדינת", "הים", "כהן", "מניף", "על", "ידו:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev wavedSlaughtered (individualPeace leperGuilt : Bool) : Bool := individualPeace && !leperGuilt
abbrev wavers (owners : Nat) : Nat := if owners = 0 then 0 else 1

theorem textualCase (p : Bool) :
    ((words.drop 35).take 5 = ["אותו", "אותו", "למעוטי", "אשם", "מצורע"]) ∧
    (wavedSlaughtered true false = true ∧ wavedSlaughtered p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 42).take 9 = ["חמשה", "שהביאו", "קרבן", "אחד", "אחד", "מניף", "על", "ידי", "כולם"]) ∧
    (wavers 5 = 1 ∧ wavers 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WavingForFiveOwners
