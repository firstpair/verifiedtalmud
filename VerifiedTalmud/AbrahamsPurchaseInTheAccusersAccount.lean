import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 15b:12. Count the same designation in the three roles before the exposition of Abraham’s faithfulness. Take the bracketed reading of four hundred silver shekels in the account attributed to Satan. Assume sufficient funds and no other expenditure. -/
namespace Talmud.AbrahamsPurchaseInTheAccusersAccount
open Catalog

def words : List String := ["(איוב", "א,", "ו)", "ויהי", "היום", "ויבאו", "בני", "האלהים", "להתיצב", "על", "ה'", "ויבא", "גם", "השטן", "בתוכם", "ויאמר", "ה'", "אל", "השטן", "מאין", "תבא", "ויען", "השטן", "וגו'", "אמר", "לפניו", "רבש\"ע", "שטתי", "בכל", "העולם", "כולו", "ולא", "מצאתי", "נאמן", "כעבדך", "אברהם", "שאמרת", "לו", "(בראשית", "יג,", "יז)", "קום", "התהלך", "בארץ", "לארכה", "ולרחבה", "כי", "לך", "אתננה", "ואפילו", "הכי", "בשעה", "שלא", "מצא", "מקום", "לקבור", "את", "שרה", "[עד", "שקנה", "בד'", "מאות", "שקל", "כסף]", "לא", "הרהר", "אחר", "מדותיך"]

abbrev purchase : Nat := 4 * 100
abbrev opening := words.take 24

def inPassage (p : Person) : Bool :=
  if p = «satan» then decide ((words.drop 13).take 1 = ["השטן"]) else
  if p = «abraham» then decide ((words.drop 35).take 1 = ["אברהם"]) else
  if p = «sarah» then decide ((words.drop 57).take 1 = ["שרה"]) else
  false

theorem textualCase  :
    (inPassage «satan» = true ∧
     inPassage «abraham» = true ∧
     inPassage «sarah» = true ∧
     (words.drop 11).take 4 = ["ויבא", "גם", "השטן", "בתוכם"] ∧
     (words.drop 15).take 8 = ["ויאמר", "ה'", "אל", "השטן", "מאין", "תבא", "ויען", "השטן"]) ∧
    (opening.count "השטן" = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Nat) :
    (inPassage «satan» = true ∧
     inPassage «abraham» = true ∧
     inPassage «sarah» = true ∧
     (words.drop 52).take 16 = ["שלא", "מצא", "מקום", "לקבור", "את", "שרה", "[עד", "שקנה", "בד'", "מאות", "שקל", "כסף]", "לא", "הרהר", "אחר", "מדותיך"]) ∧
    (purchase ≤ b → b - purchase + 400 = b) := by
  refine ⟨by decide, ?_⟩
  unfold purchase; omega

end Talmud.AbrahamsPurchaseInTheAccusersAccount
