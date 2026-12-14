import VerifiedTalmud.Catalog
/-! 72a:8–9. The flags mark tearing and a priestly vestment. Raḥava, citing Rav Yehuda, rules that he is flogged under “it shall not be torn”; Rav Aḥa bar Yaakov’s objection is rejected. Two: detaching the breastplate from the ephod and removing the staves from the Ark. The Amora Rabbi Elazar (ben Pedat) is meant. -/
namespace Talmud.TearingVestmentsAndRemovingStaves
open Catalog

def paragraph8 : List String := ["אמר", "רחבא", "אמר", "רב", "יהודה", "המקרע", "בגדי", "כהונה", "לוקה", "שנאמר", "(שמות", "כח,", "לב)", "לא", "יקרע", "מתקיף", "לה", "רב", "אחא", "בר", "יעקב", "ודילמא", "הכי", "קאמר", "רחמנא", "נעביד", "ליה", "שפה", "כי", "היכי", "דלא", "ניקרע", "מי", "כתיב", "שלא", "יקרע"]
def paragraph9 : List String := ["(ואמר)", "ר'", "אלעזר", "המזיח", "חושן", "מעל", "האפוד", "והמסיר", "בדי", "ארון", "לוקה", "שנאמר", "(שמות", "כח,", "כח)", "לא", "יזח", "(שמות", "כה,", "טו)", "ולא", "יסורו", "מתקיף", "לה", "רב", "אחא", "בר", "יעקב", "ודילמא", "כי", "קאמר", "רחמנא", "חדקינהו", "ועבדינהו", "שפיר", "כדי", "שלא", "יזח", "ולא", "יסורו", "מי", "כתיב", "שלא", "יזח", "ושלא", "יסורו"]

def words : List String := paragraph8 ++ paragraph9
abbrev flogged (tears vestment : Bool) := tears && vestment
abbrev acts (breastplate staves : Nat) : Nat := breastplate + staves

def inPassage (p : Person) : Bool :=
  if p = «rahava» then decide ((words.drop 0).take 2 = ["אמר", "רחבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 17).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 38).take 1 = ["אלעזר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rahava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 5).take 4 = ["המקרע", "בגדי", "כהונה", "לוקה"]) ∧
    (flogged true true = true ∧ flogged t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (n : Nat) :
    (inPassage «rahava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 39).take 7 = ["המזיח", "חושן", "מעל", "האפוד", "והמסיר", "בדי", "ארון"]) ∧
    (acts 1 1 = 2 ∧ acts n 0 = n) := by
  refine ⟨by decide, ?_⟩
  unfold acts
  omega

end Talmud.TearingVestmentsAndRemovingStaves
