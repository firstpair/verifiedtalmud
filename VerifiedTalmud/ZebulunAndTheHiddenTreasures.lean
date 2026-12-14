import VerifiedTalmud.Catalog
/-! 6a:7–8. Fields and vineyards for his brothers, mountains and hills for himself. Rav Yosef’s teaching names three treasures of his shore, the ḥilazon, the tarit fish and white glass. Whoever takes them from him without paying gains nothing. -/
namespace Talmud.ZebulunAndTheHiddenTreasures
open Catalog

def paragraph7 : List String := ["אמר", "זבולון", "לפני", "הקב\"ה", "רבונו", "של", "עולם", "לאחיי", "נתת", "להם", "שדות", "וכרמים", "ולי", "נתת", "הרים", "וגבעות", "לאחיי", "נתת", "להם", "ארצות", "ולי", "נתת", "ימים", "ונהרות", "אמר", "לו", "כולן", "צריכין", "לך", "ע\"י", "חלזון", "שנאמר", "[(דברים", "לג,", "יט)", "עמים", "הר", "יקראו]", "ושפוני", "טמוני", "חול"]
def paragraph8 : List String := ["תני", "רב", "יוסף", "שפוני", "זה", "חלזון", "טמוני", "זו", "טרית", "חול", "זו", "זכוכית", "לבנה", "אמר", "לפניו", "רבונו", "של", "עולם", "מי", "מודיעני", "אמר", "לו", "(דברים", "לג,", "יט)", "שם", "יזבחו", "זבחי", "צדק", "סימן", "זה", "יהא", "לך", "כל", "הנוטל", "ממך", "בלא", "דמים", "אינו", "מועיל", "בפרקמטיא", "שלו", "כלום"]

def words : List String := paragraph7 ++ paragraph8
abbrev profits (tookFromZebulun paid : Bool) := !tookFromZebulun || paid

def inPassage (p : Person) : Bool :=
  if p = «zevulun» then decide ((words.drop 0).take 2 = ["אמר", "זבולון"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 41).take 3 = ["תני", "רב", "יוסף"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «zevulun» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 6 = ["שדות", "וכרמים", "ולי", "נתת", "הרים", "וגבעות"]) ∧
    (a = 2 → b = 2 → a + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    (inPassage «zevulun» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 74).take 10 = ["כל", "הנוטל", "ממך", "בלא", "דמים", "אינו", "מועיל", "בפרקמטיא", "שלו", "כלום"]) ∧
    (profits true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ZebulunAndTheHiddenTreasures
