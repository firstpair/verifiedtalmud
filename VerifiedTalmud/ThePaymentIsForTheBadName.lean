import VerifiedTalmud.Catalog
/-! 15a:7–8. The first flag marks Rava’s answer, the second the defamation, the third that the defamation could bring about her death. The objection suggests the larger fine is because his claim could bring her execution. The flags are as before. Rava reads the verse: the payment is because of the bad name he brought out, so it is for the speech itself and not for the danger of death. -/
namespace Talmud.ThePaymentIsForTheBadName
open Catalog

def paragraph7 : List String := ["גמ׳", "ממאי", "דלמא", "משום", "דקא", "גרים", "לה", "קטלא", "דכתיב", "(דברים", "כב,", "כ)", "ואם", "אמת", "היה", "הדבר", "וגו'", "והוציאו", "את", "הנערה", "וגו'"]
def paragraph8 : List String := ["אמר", "רבא", "אמר", "קרא", "(דברים", "כב,", "יט)", "כי", "הוציא", "שם", "רע", "על", "שם", "רע", "שהוציא:"]

def words : List String := paragraph7 ++ paragraph8
abbrev reason (rava defamation causesDeath : Bool) : Bool := if rava then defamation else causesDeath

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 22).take 1 = ["רבא"]) else
  false

theorem textualCase (d c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 6 = ["דלמא", "משום", "דקא", "גרים", "לה", "קטלא"]) ∧
    (reason false d c = c) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

theorem consequence (d c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 28).take 7 = ["כי", "הוציא", "שם", "רע", "על", "שם", "רע"]) ∧
    (reason true d c = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

end Talmud.ThePaymentIsForTheBadName
