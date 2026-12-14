import VerifiedTalmud.Catalog
/-! 81b:11–13. The first flag marks that the impurity became known after the sprinkling, the second the later version of Mar bar Rav Ashi’s statement. In the first version only knowledge after the sprinkling is covered. The flags are as before. Even if it became known before the sprinkling, the frontplate appeases. -/
namespace Talmud.FrontplateAndImpurityOfTheDeep
open Catalog

def paragraph11 : List String := ["אמר", "מר", "בר", "רב", "אשי", "לא", "שנו", "אלא", "שנודע", "לו", "לאחר", "זריקה", "דכי", "אזדריק", "דם", "שפיר", "איזדריק", "אבל", "נודע", "לו", "לפני", "זריקה", "לא", "מרצה"]
def paragraph12 : List String := ["מיתיבי", "המוצא", "מת", "מושכב", "לרחבו", "של", "דרך", "לתרומה", "טמא", "לנזיר", "ועושה", "פסח", "טהור", "וכל", "טמא", "וטהור", "להבא", "הוא"]
def paragraph13 : List String := ["אלא", "אי", "איתמר", "הכי", "איתמר", "אמר", "מר", "בר", "רב", "אשי", "לא", "תימא", "נודע", "לו", "לאחר", "זריקה", "הוא", "דמרצה", "אבל", "נודע", "לו", "לפני", "זריקה", "לא", "מרצה", "אלא", "אפילו", "נודע", "לו", "לפני", "זריקה", "מרצה:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev appeases (knownAfterSprinkling laterVersion : Bool) : Bool := knownAfterSprinkling || laterVersion

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 0).take 6 = ["אמר", "מר", "בר", "רב", "אשי", "לא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 5).take 7 = ["לא", "שנו", "אלא", "שנודע", "לו", "לאחר", "זריקה"]) ∧
    (appeases k false = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 67).take 7 = ["אלא", "אפילו", "נודע", "לו", "לפני", "זריקה", "מרצה:"]) ∧
    (appeases k true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.FrontplateAndImpurityOfTheDeep
