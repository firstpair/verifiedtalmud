import VerifiedTalmud.Catalog
/-! 51a:1. Abaye questions Rava at Avodah Zarah 50b:12–13. Compare the liquid example with the second example under the explanation in 51a:1. Test only whether the material scatters. The first example already satisfies the condition in the exchange between Abaye and Rava. The response specifies the moist case for the second. -/
namespace Talmud.TheAnswerAboutScattering
open Catalog

def words : List String := ["חייב", "בשלמא", "עביט", "של", "מימי", "רגלים", "איכא", "זריקה", "משתברת", "אלא", "צואה", "מאי", "זריקה", "משתברת", "איכא", "בצואה", "לחה"]

def context50bp12 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "עבודת", "כוכבים", "שעובדין", "אותה", "במקל", "שבר", "מקל", "בפניה", "חייב", "זרק", "מקל", "בפניה", "פטור", "א\"ל", "אביי", "לרבא", "מאי", "שנא", "שבר", "דהוה", "ליה", "כעין", "זביחה", "זרק", "נמי", "הוה", "ליה", "כעין", "זריקה", "אמר", "ליה", "בעינא", "זריקה", "משתברת", "וליכא"]
abbrev scatters1881 (liquid moist : Bool) := liquid || moist
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context50bp12.drop 19).take 1 = ["אביי"]) else
  if p = «rava» then decide ((context50bp12.drop 20).take 1 = ["לרבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 3 = ["איכא", "זריקה", "משתברת"] ∧
     (words.drop 15).take 2 = ["בצואה", "לחה"]) ∧
    (scatters1881 l true ≠ scatters1881 l false ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 6 = ["אלא", "צואה", "מאי", "זריקה", "משתברת", "איכא"] ∧
     (words.drop 15).take 2 = ["בצואה", "לחה"]) ∧
    (scatters1881 true a = scatters1881 false b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheAnswerAboutScattering
