import VerifiedTalmud.Catalog
/-! 17a:7–8. Mar Ukva, and in another version Rav Ḥisda in his name, says two daughters cry from Gehenna, “give, give”: heresy and the government. The number is the count of daughters. Since those who go do not return, how could they attain the paths of life? The verse means: even if they return, they do not attain the paths of life. The first flag is that one went to heresy; the second that one returned. -/
namespace Talmud.TwoDaughtersOfTheLeech
open Catalog

def paragraph7 : List String := ["(משלי", "ל,", "טו)", "לעלוקה", "שתי", "בנות", "הב", "הב", "מאי", "הב", "הב", "אמר", "מר", "עוקבא", "[קול]", "שתי", "בנות", "שצועקות", "מגיהנם", "ואומרות", "בעוה\"ז", "הבא", "הבא", "ומאן", "נינהו", "מינות", "והרשות", "איכא", "דאמרי", "אמר", "רב", "חסדא", "אמר", "מר", "עוקבא", "קול", "גיהנם", "צועקת", "ואומרת", "הביאו", "לי", "שתי", "בנות", "שצועקות", "ואומרות", "בעולם", "הזה", "הבא", "הבא"]
def paragraph8 : List String := ["(משלי", "ב,", "יט)", "כל", "באיה", "לא", "ישובון", "ולא", "ישיגו", "אורחות", "חיים", "וכי", "מאחר", "שלא", "שבו", "היכן", "ישיגו", "ה\"ק", "ואם", "ישובו", "לא", "ישיגו", "אורחות", "חיים"]

def words : List String := paragraph7 ++ paragraph8
abbrev daughters : Nat := 2
abbrev attains (wentToHeresy returned : Bool) : Bool := !wentToHeresy && (returned || !returned)

def inPassage (p : Person) : Bool :=
  if p = «mar-ukva» then decide ((words.drop 12).take 2 = ["מר", "עוקבא"]) else
  if p = «rav-chisda» then decide ((words.drop 30).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «mar-ukva» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 4).take 2 = ["שתי", "בנות"]) ∧
    (daughters + n = n + 2) := by
  refine ⟨by decide, ?_⟩
  unfold daughters
  omega

theorem consequence (r : Bool) :
    (inPassage «mar-ukva» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 67).take 6 = ["ואם", "ישובו", "לא", "ישיגו", "אורחות", "חיים"]) ∧
    (attains true r = false ∧ attains false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoDaughtersOfTheLeech
