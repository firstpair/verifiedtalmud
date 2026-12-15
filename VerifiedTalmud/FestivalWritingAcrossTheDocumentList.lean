import VerifiedTalmud.Catalog
/-! 18b:4–5. Count each named class once. Valuation and maintenance letters are separate classes. Release denotes ḥalitza and selection the documents of arbitration. Count the listed classes only. -/
namespace Talmud.FestivalWritingAcrossTheDocumentList
open Catalog

def paragraph4 : List String := ["מתני׳", "ואלו", "כותבין", "במועד", "קדושי", "נשים", "וגיטין", "ושוברין", "דייתיקי", "מתנה", "ופרוזבולין", "איגרות", "שום", "ואיגרות", "מזון"]
def paragraph5 : List String := ["שטרי", "חליצה", "ומיאונים", "ושטרי", "בירורין", "גזרות", "בית", "דין", "ואיגרות", "של", "רשות:"]

def words : List String := paragraph4 ++ paragraph5
inductive Document where | betrothal | divorce | receipt | will | gift | prosbol | valuation | support | release | refusal | selection | ruling | letter deriving DecidableEq
open Document
abbrev opening : List Document := [betrothal,divorce,receipt,will,gift,prosbol,valuation,support]
abbrev continuation : List Document := [release,refusal,selection,ruling,letter]
abbrev permitted (d : Document) := d ∈ opening ++ continuation

theorem textualCase  :
    ((words.drop 1).take 7 = ["ואלו", "כותבין", "במועד", "קדושי", "נשים", "וגיטין", "ושוברין"] ∧
     (words.drop 8).take 7 = ["דייתיקי", "מתנה", "ופרוזבולין", "איגרות", "שום", "ואיגרות", "מזון"]) ∧
    (opening.length = 8 ∧ opening.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 11 = ["שטרי", "חליצה", "ומיאונים", "ושטרי", "בירורין", "גזרות", "בית", "דין", "ואיגרות", "של", "רשות:"]) ∧
    ((opening ++ continuation).length = 13 ∧ (opening ++ continuation).Nodup ∧ permitted ruling ∧ permitted letter) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FestivalWritingAcrossTheDocumentList
