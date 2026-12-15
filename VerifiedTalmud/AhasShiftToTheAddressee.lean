import VerifiedTalmud.Catalog
/-! 3:13:3–5. Compare the repeated phrase with the second-person reading. The explanation identifies the addressee as the beneficiary. The first-person plural completion formula follows Rabbi Aha’s second-person gloss. Compare the two paragraph boundaries without assigning the closing prayer to him. -/
namespace Talmud.AhasShiftToTheAddressee
open Catalog

def paragraph3 : List String := ["אַמַר", "רִבִּי", "אָחָא", "כְּתִיב", "יְי", "חָפֵץ", "לְמַעַן", "צִדְקוֹ", "לְמַעַן", "צִדְקוֹ", "לְמַעַן", "צַדֶּקְךָ", "בִּשְׁבִיל", "לְזַכּוֹתָךְ", "אָמַרְתִּיהָ", "לָךְ."]
def paragraph4 : List String := ["זכינו", "להשלים", "בשלום", "נזכה", "ונחיה", "להשלים", "ללמד", "וללמד", "את", "כל", "ש׳", "סדרי", "משנה", "בשלום", "אמן"]
def paragraph5 : List String := ["ברוך", "יי", "לעולם", "אמן", "ואמן", "ברוך", "שם", "כבוד", "מלכותו", "לעולם", "ועד]"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev repeated := (paragraph3.drop 6).take 2
abbrev question := (paragraph3.drop 8).take 2
abbrev answer := (paragraph3.drop 10).take 2

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 1).take 2 = ["רִבִּי", "אָחָא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha» = true ∧
     (words.drop 6).take 6 = ["לְמַעַן", "צִדְקוֹ", "לְמַעַן", "צִדְקוֹ", "לְמַעַן", "צַדֶּקְךָ"] ∧
     (words.drop 12).take 4 = ["בִּשְׁבִיל", "לְזַכּוֹתָךְ", "אָמַרְתִּיהָ", "לָךְ."]) ∧
    (repeated = question ∧ question.head? = answer.head? ∧ question.getLast? ≠ answer.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha» = true ∧
     (words.drop 16).take 3 = ["זכינו", "להשלים", "בשלום"] ∧
     (words.drop 31).take 5 = ["ברוך", "יי", "לעולם", "אמן", "ואמן"]) ∧
    (paragraph3.getLast? = some "לָךְ." ∧ paragraph4.head? = some "זכינו" ∧ paragraph5.head? = some "ברוך") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AhasShiftToTheAddressee
