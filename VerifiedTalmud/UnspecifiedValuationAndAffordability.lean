import VerifiedTalmud.Catalog
/-! 4b:10–11. The first flag marks that affordability applies, the second a poor donor; payments are in shekels. In the first version Rav Naḥman citing Rabba bar Avuha says it does not, so even a poor man gives three shekels. In the second version affordability does apply, so a poor man may give one shekel. -/
namespace Talmud.UnspecifiedValuationAndAffordability
open Catalog

def paragraph10 : List String := ["ואלא", "קרא", "למה", "לי", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "לומר", "שאינו", "נידון", "בהשג", "יד", "מאי", "טעמא", "כמפרש", "דמי"]
def paragraph11 : List String := ["איכא", "דאמרי", "אמ'", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "נידון", "בהשג", "יד", "פשיטא", "מהו", "דתימא", "כמפרש", "דמי", "קמשמע", "לן"]

def words : List String := paragraph10 ++ paragraph11
abbrev minPay (affordability poor : Bool) : Nat := if affordability && poor then 1 else 3

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 8).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 11).take 5 = ["לומר", "שאינו", "נידון", "בהשג", "יד"]) ∧
    (minPay false p = 3) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 29).take 4 = ["נידון", "בהשג", "יד", "פשיטא"]) ∧
    (minPay true true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnspecifiedValuationAndAffordability
