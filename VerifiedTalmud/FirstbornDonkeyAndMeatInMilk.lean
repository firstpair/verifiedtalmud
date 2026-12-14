import VerifiedTalmud.Catalog
/-! 57b:8–9. Rabbi Yehuda forbids it and Rabbi Shimon permits it. After its neck is broken all agree it is forbidden, so the Mishnah fits both. One for eating, one for benefit and one for cooking. -/
namespace Talmud.FirstbornDonkeyAndMeatInMilk
open Catalog

def paragraph8 : List String := ["בפטר", "חמור", "נימא", "מתניתין", "דלא", "כר'", "שמעון", "דתניא", "פטר", "חמור", "אסור", "בהנאה", "דברי", "ר'", "יהודה", "ור'", "שמעון", "מתיר", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "לאחר", "עריפה", "ודברי", "הכל"]
def paragraph9 : List String := ["בשר", "בחלב", "מנלן", "דתנא", "דבי", "ר'", "ישמעאל", "(שמות", "כג,", "יט)", "לא", "תבשל", "גדי", "בחלב", "אמו", "ג\"פ", "אחד", "איסור", "אכילה", "ואחד", "איסור", "הנאה", "ואחד", "איסור", "בישול"]

def words : List String := paragraph8 ++ paragraph9
abbrev benefitForbidden (neckBroken yehudaView : Bool) := neckBroken || yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 3 = ["דברי", "ר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 2 = ["שמעון", "מתיר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 18).take 5 = ["אמר", "רב", "נחמן", "אמר", "רבה"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 22).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (n y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 25).take 4 = ["לאחר", "עריפה", "ודברי", "הכל"]) ∧
    (benefitForbidden n y = false ↔ n = false ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases y <;> decide

theorem consequence (e b c : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 45).take 9 = ["אחד", "איסור", "אכילה", "ואחד", "איסור", "הנאה", "ואחד", "איסור", "בישול"]) ∧
    (e = 1 → b = 1 → c = 1 → e + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FirstbornDonkeyAndMeatInMilk
