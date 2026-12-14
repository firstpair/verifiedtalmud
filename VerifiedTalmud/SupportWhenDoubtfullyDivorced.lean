import VerifiedTalmud.Catalog
/-! 74a:5. Count Rabbi Zeira, Rabba bar Yirmeya and Shmuel as one each. The second flag marks the status “divorced and not divorced.” -/
namespace Talmud.SupportWhenDoubtfullyDivorced
open Catalog

def words : List String := ["וחכ\"א", "מגורשת", "ואינה", "מגורשת", "חכמים", "היינו", "רבי", "יוסי", "איכא", "בינייהו", "דרבי", "זירא", "דאמר", "רבי", "זירא", "אמר", "רבה", "בר", "ירמיה", "אמר", "שמואל", "כל", "מקום", "שאמרו", "חכמים", "מגורשת", "ואינה", "מגורשת", "בעלה", "חייב", "במזונותיה:"]

abbrev owesSupport (married doubtfullyDivorced : Bool) := married || doubtfullyDivorced

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 11).take 1 = ["זירא"]) else
  if p = «rabba-bar-yirmeya» then decide ((words.drop 16).take 3 = ["רבה", "בר", "ירמיה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabba-bar-yirmeya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 12).take 9 = ["דאמר", "רבי", "זירא", "אמר", "רבה", "בר", "ירמיה", "אמר", "שמואל"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabba-bar-yirmeya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 28).take 3 = ["בעלה", "חייב", "במזונותיה:"]) ∧
    (owesSupport false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SupportWhenDoubtfullyDivorced
