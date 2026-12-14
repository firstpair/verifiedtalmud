import VerifiedTalmud.Catalog
/-! 19b:5–7. In vows one follows common speech, which counts the hand to the elbow; the Temple washing to the wrist is a received halakha. The first flag marks a vow. By Torah law, as the school of Menashe taught, it is the whole upper arm (קיבורית). The school is assigned to the catalog Menasheh entry. -/
namespace Talmud.HandInVowsAndTefillin
open Catalog

def paragraph5 : List String := ["ביד", "עד", "האציל", "ורמינהו", "קידוש", "ידים", "ורגלים", "במקדש", "עד", "הפרק"]
def paragraph6 : List String := ["דאורייתא", "עד", "הפרק", "בנדרים", "הלך", "אחר", "לשון", "בני", "אדם", "ודאורייתא", "עד", "הפרק", "והא", "גבי", "תפילין", "דכתיב", "{שמות", "יג", "}", "ידך", "ותנא", "דבי", "מנשה", "ידך", "זו", "קיבורית"]
def paragraph7 : List String := ["דאורייתא", "קיבורית", "כולה", "בנדרים", "הלך", "אחר", "לשון", "בני", "אדם", "וקידוש", "ידים", "ורגלים", "במקדש", "הילכתא", "גמירי", "לה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev extent (inVows sanctifying : Bool) : String := if inVows then "elbow" else if sanctifying then "wrist" else "whole upper arm"

def inPassage (p : Person) : Bool :=
  if p = «menasheh-(amora)» then decide ((words.drop 32).take 1 = ["מנשה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «menasheh-(amora)» = true ∧
     (words.drop 0).take 10 = ["ביד", "עד", "האציל", "ורמינהו", "קידוש", "ידים", "ורגלים", "במקדש", "עד", "הפרק"]) ∧
    (extent true s = "elbow" ∧ extent false true = "wrist") := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «menasheh-(amora)» = true ∧
     (words.drop 36).take 3 = ["דאורייתא", "קיבורית", "כולה"]) ∧
    (extent false false = "whole upper arm") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandInVowsAndTefillin
