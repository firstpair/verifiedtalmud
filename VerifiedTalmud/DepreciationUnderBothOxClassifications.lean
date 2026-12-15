import VerifiedTalmud.Catalog
/-! 15a:15–18. Compare total receipts with identical payment before and after depreciation. Use the same currency for both quantities. Let the full award be twice h. The injured party retains the carcass in both cases. -/
namespace Talmud.DepreciationUnderBothOxClassifications
open Catalog

def paragraph15 : List String := ["תנן", "הניזק", "והמזיק", "בתשלומין", "בשלמא", "למאן", "דאמר", "פלגא", "נזקא", "ממונא", "היינו", "דשייך", "ניזק", "בתשלומין", "אלא", "למ\"ד", "פלגא", "נזקא", "קנסא", "השתא", "דלאו", "דידיה", "שקיל", "בתשלומין", "איתיה"]
def paragraph16 : List String := ["לא", "נצרכא", "אלא", "לפחת", "נבילה"]
def paragraph17 : List String := ["פחת", "נבילה", "הא", "תנא", "ליה", "רישא", "תשלומי", "נזק", "מלמד", "שהבעלים", "מטפלין", "בנבילה"]
def paragraph18 : List String := ["חדא", "בתם", "וחדא", "במועד"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
abbrev recovered (payment carcass : Nat) := payment + carcass

theorem textualCase (p a b : Nat) :
    ((words.drop 1).take 3 = ["הניזק", "והמזיק", "בתשלומין"] ∧
     (words.drop 25).take 5 = ["לא", "נצרכא", "אלא", "לפחת", "נבילה"]) ∧
    (recovered p a - recovered p b = a - b) := by
  refine ⟨by decide, ?_⟩
  unfold recovered
  omega

theorem consequence (h a b : Nat) :
    ((words.drop 39).take 3 = ["שהבעלים", "מטפלין", "בנבילה"] ∧
     (words.drop 42).take 4 = ["חדא", "בתם", "וחדא", "במועד"]) ∧
    (recovered h a - recovered h b = recovered (2*h) a - recovered (2*h) b) := by
  refine ⟨by decide, ?_⟩
  unfold recovered
  omega

end Talmud.DepreciationUnderBothOxClassifications
