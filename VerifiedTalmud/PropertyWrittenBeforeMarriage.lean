import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 151a:5–6. The flags mark that she wrote the deed in order to marry and that she did marry. The flags mark that she revealed that the deed was for the sake of the marriage and that she married and was divorced. -/
namespace Talmud.PropertyWrittenBeforeMarriage
open Catalog

def paragraph5 : List String := ["אימיה", "דרב", "זוטרא", "בר", "טוביא", "כתבינהו", "לנכסה", "לרב", "זוטרא", "בר", "טוביא", "דבעיא", "לאנסובי", "ליה", "לרב", "זביד", "אינסיבא", "וגרשה", "אתיא", "לקמיה", "דרב", "ביבי", "בר", "אביי", "אמר", "משום", "אנסובי", "והא", "אינסיבא"]
def paragraph6 : List String := ["אמר", "ליה", "רב", "הונא", "בריה", "דרב", "יהושע", "משום", "דאתו", "ממולאי", "אמריתו", "מילי", "מולייתא", "אפילו", "למאן", "דאמר", "מברחת", "קני", "הני", "מילי", "היכא", "דלא", "גליא", "דעתה", "אבל", "הכא", "גליא", "דעתה", "דמשום", "אינסובי", "הוא", "והא", "אינסיבא", "ואיגרשה"]

def words : List String := paragraph5 ++ paragraph6
abbrev giftStands (forMarriage married : Bool) := forMarriage && married
abbrev recovers (revealedPurpose marriageEnded : Bool) := revealedPurpose && marriageEnded

def inPassage (p : Person) : Bool :=
  if p = «rav-zutra-b-tuviah» then decide ((words.drop 7).take 4 = ["לרב", "זוטרא", "בר", "טוביא"]) else
  if p = «rav-zevid» then decide ((words.drop 14).take 2 = ["לרב", "זביד"]) else
  if p = «rav-bivi-b-abaye» then decide ((words.drop 20).take 4 = ["דרב", "ביבי", "בר", "אביי"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 31).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (f m : Bool) :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 25).take 4 = ["משום", "אנסובי", "והא", "אינסיבא"]) ∧
    (giftStands f m = true ↔ (f = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem consequence (r d : Bool) :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 57).take 6 = ["דמשום", "אינסובי", "הוא", "והא", "אינסיבא", "ואיגרשה"]) ∧
    (recovers r d = true ↔ (r = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

end Talmud.PropertyWrittenBeforeMarriage
