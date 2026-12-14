import VerifiedTalmud.Catalog
/-! 22a:15–16. The flags record that a gentile acts, that the patient assists, and that assistance counts as an act. Rav Hamnuna, also cited, has namesakes and is not modeled. Amemar answers Rav Ashi with the reply once given to Rav Zevid. -/
namespace Talmud.EyePaintByGentile
open Catalog

def paragraph15 : List String := ["אמימר", "שרי", "למכחל", "עינא", "מנכרי", "בשבתא", "איכא", "דאמרי", "אמימר", "גופיה", "כחל", "עינא", "מנכרי", "בשבתא", "אמר", "ליה", "רב", "אשי", "לאמימר", "מאי", "דעתיך", "דאמר", "עולא", "בריה", "דרב", "עילאי", "כל", "צרכי", "חולה", "עושין", "ע\"י", "נכרי", "בשבת", "ואמר", "רב", "המנונא", "כל", "דבר", "שאין", "בו", "סכנה", "אומר", "לנכרי", "ועושה"]
def paragraph16 : List String := ["הני", "מילי", "היכא", "דלא", "מסייע", "בהדיה", "אבל", "מר", "קא", "מסייע", "בהדיה", "דקא", "עמיץ", "ופתח", "אמר", "ליה", "איכא", "רב", "זביד", "דקאי", "כותך", "ושניי", "ליה", "מסייע", "אין", "בו", "ממש"]

def words : List String := paragraph15 ++ paragraph16
abbrev allowed (gentile assists assistCounts : Bool) := gentile && !(assists && assistCounts)

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 1 = ["אמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 17).take 1 = ["אשי"]) else
  if p = «rav-ulla-b-rav-ilai» then decide ((words.drop 22).take 4 = ["עולא", "בריה", "דרב", "עילאי"]) else
  if p = «rav-zevid» then decide ((words.drop 62).take 1 = ["זביד"]) else
  false

theorem textualCase (g c : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-ulla-b-rav-ilai» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 26).take 4 = ["כל", "צרכי", "חולה", "עושין"]) ∧
    (allowed g false c = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-ulla-b-rav-ilai» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 67).take 4 = ["מסייע", "אין", "בו", "ממש"]) ∧
    (allowed true a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.EyePaintByGentile
