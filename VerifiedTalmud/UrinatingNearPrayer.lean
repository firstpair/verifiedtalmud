import VerifiedTalmud.Catalog
/-! 27b:12–13. The first flag marks a place within four cubits of prayer, the second a place whose sanctity is fixed. Shmuel permits urinating there. From Rabbi Yehuda’s ruling and the Rabbis’ answer: only a synagogue, whose sanctity is fixed, is protected. -/
namespace Talmud.UrinatingNearPrayer
open Catalog

def paragraph12 : List String := ["וחכ\"א", "מוכרין", "אותו", "ממכר", "עולם", "וכו':", "אר\"י", "אמר", "שמואל", "מותר", "לאדם", "להשתין", "מים", "בתוך", "ד'", "אמות", "של", "תפלה"]
def paragraph13 : List String := ["אמר", "רב", "יוסף", "מאי", "קמ\"ל", "תנינא", "ר'", "יהודה", "אומר", "מוכרין", "אותה", "לשום", "חצר", "ולוקח", "מה", "שירצה", "יעשה", "ואפילו", "רבנן", "לא", "קאמרי", "אלא", "בית", "הכנסת", "דקביע", "קדושתיה", "אבל", "ד\"א", "דלא", "קביע", "קדושתייהו", "לא"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayUrinate (withinFourCubits fixedSanctity : Bool) := !(withinFourCubits && fixedSanctity)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 18).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 5 = ["מותר", "לאדם", "להשתין", "מים", "בתוך"]) ∧
    (mayUrinate w false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 40).take 4 = ["בית", "הכנסת", "דקביע", "קדושתיה"]) ∧
    (mayUrinate true true = false ∧ (mayUrinate w f = false ↔ (w = true ∧ f = true))) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases f <;> decide

end Talmud.UrinatingNearPrayer
