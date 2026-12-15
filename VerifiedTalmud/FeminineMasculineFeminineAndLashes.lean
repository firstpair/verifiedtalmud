import VerifiedTalmud.Catalog
/-! 43b:11–12. The verse opens and closes in the feminine with a masculine form in the middle, so it speaks of impurity of the body. The Hebrew titles him ר׳ while the English calls him Rav. The flags mark the feminine opening and close. Had only the lenient been stated, one would say: lashes for the lenient and death for the stringent; so the stringent are stated as well. -/
namespace Talmud.FeminineMasculineFeminineAndLashes
open Catalog

def paragraph11 : List String := ["הכי", "אמר", "ר'", "יצחק", "בר", "אבודימי", "הואיל", "ופתח", "הכתוב", "בלשון", "נקבה", "וסיים", "בלשון", "נקבה", "ולשון", "זכר", "באמצע", "בטומאת", "הגוף", "הכתוב", "מדבר"]
def paragraph12 : List String := ["מתניתא", "דתניא", "אם", "נאמרו", "קלות", "למה", "נאמרו", "חמורות", "ואם", "נאמר", "חמורות", "למה", "נאמר", "קלות", "אם", "נאמר", "קלות", "ולא", "חמורות", "הייתי", "אומר", "על", "הקלות", "בלאו", "ועל", "החמורות", "במיתה", "לכך", "נאמר", "חמורות", "ואם", "נאמר", "חמורות", "ולא", "נאמרו", "קלות", "הייתי", "אומר", "על", "החמורות", "יהא", "חייב", "ועל", "הקלות", "יהא", "פטור", "לכך", "נאמר", "קלות"]

def words : List String := paragraph11 ++ paragraph12
abbrev bodyImpurity (p : Person) (startFem endFem : Bool) : Bool := decide (p = «rav-yitzhak-b-avudimi») && startFem && endFem
abbrev penalty (stringent : Bool) : String := if stringent then "death" else "lashes"

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 2).take 4 = ["ר'", "יצחק", "בר", "אבודימי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 6).take 11 = ["הואיל", "ופתח", "הכתוב", "בלשון", "נקבה", "וסיים", "בלשון", "נקבה", "ולשון", "זכר", "באמצע"]) ∧
    (bodyImpurity «rav-yitzhak-b-avudimi» true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 40).take 8 = ["הייתי", "אומר", "על", "הקלות", "בלאו", "ועל", "החמורות", "במיתה"]) ∧
    (penalty false = "lashes" ∧ penalty true = "death") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FeminineMasculineFeminineAndLashes
