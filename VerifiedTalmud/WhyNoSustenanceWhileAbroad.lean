import VerifiedTalmud.Catalog
/-! 107a:3–5. The flags mark Rav Pappa’s reason, an adult wife, and earnings that suffice. Rav Zevid fears he left her a bundle of money, which applies to an adult; Rav Pappa fears he told her to live on her earnings, which fails when they do not suffice. He would not leave money with a minor, so Rav Zevid’s reason fails, but her sufficient earnings satisfy Rav Pappa’s. -/
namespace Talmud.WhyNoSustenanceWhileAbroad
open Catalog

def paragraph3 : List String := ["מ\"ט", "רב", "זביד", "אמר", "אימא", "צררי", "אתפסה", "רב", "פפא", "אמר", "חיישינן", "שמא", "אמר", "לה", "צאי", "מעשה", "ידיך", "במזונותיך"]
def paragraph4 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "גדולה", "ולא", "ספקה"]
def paragraph5 : List String := ["אי", "נמי", "קטנה", "וספקה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev noSustenance (pappaView adult earningsSuffice : Bool) := if pappaView then earningsSuffice else adult

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 1).take 2 = ["רב", "זביד"]) else
  if p = «rav-pappa» then decide ((words.drop 7).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 22).take 3 = ["גדולה", "ולא", "ספקה"]) ∧
    (noSustenance p true false = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 27).take 2 = ["קטנה", "וספקה"]) ∧
    (noSustenance p false true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhyNoSustenanceWhileAbroad
