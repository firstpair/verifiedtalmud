import VerifiedTalmud.Catalog
/-! 83a:1–3. Compare the express rule for sin and guilt offerings with the extension to communal peace offerings. Hold all further requirements fixed. Compare the two tannaitic routes for every combination of sex and priestly family status. -/
namespace Talmud.TwoDerivationsForTheCommunalLambs
open Catalog

def paragraph1 : List String := ["בהדיא", "כתיב"]
def paragraph2 : List String := ["אי", "זבחי", "שלמי", "ציבור", "מרבויא", "דקראי", "אתי", "(במדבר", "יח,", "י)", "בקדש", "הקדשים", "תאכלנו", "כל", "זכר", "(בכהנים)", "יאכל", "אותו", "לימד", "על", "זבחי", "שלמי", "ציבור", "שאין", "נאכלים", "אלא", "לזכרי", "כהונה"]
def paragraph3 : List String := ["תנאי", "היא", "איכא", "דמייתי", "לה", "מהכא", "ואיכא", "דמייתי", "לה", "מהכא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev explicit1291 (male priestly : Bool) := male = true ∧ priestly = true
abbrev communal1291 (byPrecedent male priestly : Bool) := if byPrecedent then explicit1291 male priestly else priestly = true ∧ male = true

theorem textualCase (m p : Bool) :
    ((words.drop 0).take 2 = ["בהדיא", "כתיב"] ∧
     (words.drop 20).take 10 = ["לימד", "על", "זבחי", "שלמי", "ציבור", "שאין", "נאכלים", "אלא", "לזכרי", "כהונה"]) ∧
    (communal1291 false m p ↔ explicit1291 m p) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

theorem consequence (m p : Bool) :
    ((words.drop 30).take 10 = ["תנאי", "היא", "איכא", "דמייתי", "לה", "מהכא", "ואיכא", "דמייתי", "לה", "מהכא"]) ∧
    (communal1291 true m p ↔ communal1291 false m p) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

end Talmud.TwoDerivationsForTheCommunalLambs
