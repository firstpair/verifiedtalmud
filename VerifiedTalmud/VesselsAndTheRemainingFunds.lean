import VerifiedTalmud.Catalog
/-! 106b:1–3. Use the two sources in the dilemma. The chamber answer corresponds to the needs of the offering. Compare the surplus in the Chronicles citation naming Jehoiada with the allocation to workers in Kings. This is an accounting condition, leaving legal authorization open. -/
namespace Talmud.VesselsAndTheRemainingFunds
open Catalog

def paragraph1 : List String := ["כלי", "שרת", "מהו", "שיעשו", "מקדשי", "בדק", "הבית", "צורך", "מזבח", "נינהו", "ומקדשי", "בדק", "הבית", "אתו", "או", "צורך", "קרבן", "נינהו", "ומתרומת", "הלשכה", "היו", "עושין", "אותן", "א\"ל", "אין", "נעשין", "אלא", "מתרומת", "הלשכה"]
def paragraph2 : List String := ["איתיביה", "(דברי", "הימים", "ב", "כד,", "יד)", "וככלותם", "הביאו", "לפני", "המלך", "ויהוידע", "(הכהן)", "את", "שאר", "הכסף", "ויעשהו", "כלים", "לבית", "ה'", "כלי", "שרת", "וגו'"]
def paragraph3 : List String := ["א\"ל", "דאקרייך", "כתובי", "לא", "אקרייך", "נביאי", "(מלכים", "ב", "יב,", "יד)", "אך", "לא", "יעשה", "בית", "ה'", "ספות", "וגו'", "כי", "לעושי", "המלאכה", "יתנוהו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev proposedFund (altar : Bool) := if altar then "maintenance" else "chamber"
abbrev surplus (receipts work : Nat) := receipts - work

def inPassage (p : Person) : Bool :=
  if p = «yehoyada» then decide ((words.drop 39).take 1 = ["ויהוידע"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «yehoyada» = true ∧
     (words.drop 7).take 3 = ["צורך", "מזבח", "נינהו"] ∧
     (words.drop 14).take 4 = ["או", "צורך", "קרבן", "נינהו"] ∧
     (words.drop 24).take 5 = ["אין", "נעשין", "אלא", "מתרומת", "הלשכה"]) ∧
    (proposedFund a = "chamber" ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (receipts work : Nat) :
    (inPassage «yehoyada» = true ∧
     (words.drop 37).take 7 = ["לפני", "המלך", "ויהוידע", "(הכהן)", "את", "שאר", "הכסף"] ∧
     (words.drop 44).take 4 = ["ויעשהו", "כלים", "לבית", "ה'"] ∧
     (words.drop 68).take 4 = ["כי", "לעושי", "המלאכה", "יתנוהו"]) ∧
    (0 < surplus receipts work ↔ work < receipts) := by
  refine ⟨by decide, ?_⟩
  unfold surplus; omega

end Talmud.VesselsAndTheRemainingFunds
