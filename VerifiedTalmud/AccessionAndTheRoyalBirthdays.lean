import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10a:11–13. Classify observances by person and occasion, allowing dates to coincide. The earlier birthday-only explanation lacks the second distinction. Track only the stated obstacle to a king’s son succeeding. The example concerns Asveirus and Antoninus as identified in the report. -/
namespace Talmud.AccessionAndTheRoyalBirthdays
open Catalog

def paragraph11 : List String := ["והתניא", "יום", "גינוסיא", "ויום", "הלידה", "לא", "קשיא", "הא", "דידיה", "הא", "דבריה"]
def paragraph12 : List String := ["והתניא", "יום", "גינוסיא", "שלו", "יום", "גינוסיא", "של", "בנו", "ויום", "הלידה", "שלו", "ויום", "הלידה", "של", "בנו", "אלא", "מאי", "יום", "גינוסיא", "יום", "שמעמידין", "בו", "מלכם", "ולא", "קשיא", "הא", "דידיה", "הא", "דבריה"]
def paragraph13 : List String := ["ואי", "קשיא", "לך", "דלא", "מוקמי", "מלכא", "בר", "מלכא", "ע\"י", "שאלה", "מוקמי", "כגון", "אסוירוס", "בר", "אנטונינוס", "דמלך"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev event (son accession : Bool) := (son,accession)
abbrev ordinary (son request : Bool) := !son || request

def inPassage (p : Person) : Bool :=
  if p = «asveirus» then decide ((words.drop 52).take 1 = ["אסוירוס"]) else
  if p = «antoninus1» then decide ((words.drop 54).take 1 = ["אנטונינוס"]) else
  false

theorem textualCase  :
    (inPassage «asveirus» = true ∧
     inPassage «antoninus1» = true ∧
     (words.drop 12).take 14 = ["יום", "גינוסיא", "שלו", "יום", "גינוסיא", "של", "בנו", "ויום", "הלידה", "שלו", "ויום", "הלידה", "של", "בנו"] ∧
     (words.drop 30).take 4 = ["יום", "שמעמידין", "בו", "מלכם"]) ∧
    ([event false true,event true true,event false false,event true false].Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «asveirus» = true ∧
     inPassage «antoninus1» = true ∧
     (words.drop 48).take 8 = ["ע\"י", "שאלה", "מוקמי", "כגון", "אסוירוס", "בר", "אנטונינוס", "דמלך"]) ∧
    («asveirus» ≠ «antoninus1» ∧ (ordinary true r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AccessionAndTheRoyalBirthdays
