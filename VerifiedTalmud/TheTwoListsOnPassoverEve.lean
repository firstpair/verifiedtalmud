import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoGroupsOfThree
/-! 92a:10–14. Match the first three explanations to Rava’s summary in 92a:9. In the transport case the alternative routes named here do not change the classification. The mourner and the person completing purification are in the second list. The latter case stipulates coincidence with Passover eve and immersion. No general exemption follows. -/
namespace Talmud.TheTwoListsOnPassoverEve
open Catalog

def paragraph10 : List String := ["ערל", "הא", "דאמרן"]
def paragraph11 : List String := ["הזאה", "דאמר", "מר", "הזאה", "שבות", "ואינו", "דוחה", "את", "השבת"]
def paragraph12 : List String := ["איזמל", "דתניא", "כשם", "שאין", "מביאין", "אותו", "דרך", "רשות", "הרבים", "כך", "אין", "מביאין", "אותו", "דרך", "גגות", "ודרך", "חצרות", "ודרך", "קרפיפות"]
def paragraph13 : List String := ["אונן", "הא", "דאמרן"]
def paragraph14 : List String := ["מצורע", "מאי", "היא", "דתניא", "מצורע", "שחל", "שמיני", "שלו", "בערב", "הפסח", "וראה", "קרי", "בו", "ביום", "טובל", "ואוכל"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev summary1412 := Talmud.TwoGroupsOfThree.words
abbrev upheld1412 (label : String) := ((summary1412.drop 2).take 3).contains label
abbrev waived1412 (label : String) := ((summary1412.drop 9).take 3).contains label

theorem textualCase  :
    ((words.drop 0).take 3 = ["ערל", "הא", "דאמרן"] ∧
     (words.drop 6).take 6 = ["הזאה", "שבות", "ואינו", "דוחה", "את", "השבת"] ∧
     (words.drop 21).take 10 = ["כך", "אין", "מביאין", "אותו", "דרך", "גגות", "ודרך", "חצרות", "ודרך", "קרפיפות"]) ∧
    (upheld1412 "ערל" = true ∧ upheld1412 "הזאה" = true ∧ upheld1412 "ואיזמל" = true ∧ waived1412 "ואיזמל" = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 3 = ["אונן", "הא", "דאמרן"] ∧
     (words.drop 38).take 12 = ["מצורע", "שחל", "שמיני", "שלו", "בערב", "הפסח", "וראה", "קרי", "בו", "ביום", "טובל", "ואוכל"]) ∧
    (waived1412 "אונן" = true ∧ waived1412 "ומצורע" = true ∧ upheld1412 "אונן" = false ∧ upheld1412 "ומצורע" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoListsOnPassoverEve
