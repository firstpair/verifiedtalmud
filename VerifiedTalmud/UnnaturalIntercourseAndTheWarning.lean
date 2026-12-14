import VerifiedTalmud.Catalog
/-! 26b:12–13. A warning against intercourse in an atypical manner is not a valid warning. “The lyings of a woman” is plural: both manners count as intercourse. -/
namespace Talmud.UnnaturalIntercourseAndTheWarning
open Catalog

def paragraph12 : List String := ["ואלא", "שכבת", "זרע", "ל\"ל", "מיבעי", "ליה", "לכדתניא", "ש\"ז", "פרט", "לדבר", "אחר"]
def paragraph13 : List String := ["מאי", "דבר", "אחר", "אמר", "רב", "ששת", "פרט", "לשקינא", "לה", "שלא", "כדרכה", "אמר", "ליה", "רבא", "שלא", "כדרכה", "(ויקרא", "יח,", "כב)", "משכבי", "אשה", "כתיב"]

def words : List String := paragraph12 ++ paragraph13
abbrev warningValidSheshet (warned natural : Bool) := warned && natural
abbrev intercourseForRava (natural unnatural : Bool) := natural || unnatural

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 16).take 1 = ["ששת"]) else
  if p = «rava» then decide ((words.drop 24).take 1 = ["רבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 11 = ["מאי", "דבר", "אחר", "אמר", "רב", "ששת", "פרט", "לשקינא", "לה", "שלא", "כדרכה"]) ∧
    (warningValidSheshet w false = false ∧ warningValidSheshet true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 25).take 8 = ["שלא", "כדרכה", "(ויקרא", "יח,", "כב)", "משכבי", "אשה", "כתיב"]) ∧
    (intercourseForRava n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.UnnaturalIntercourseAndTheWarning
