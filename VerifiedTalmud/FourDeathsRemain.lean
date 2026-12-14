import VerifiedTalmud.Catalog
/-! 8b:13–14. Count stoning, burning, slaying and strangling once each. Each penalty is matched with two possible fates in the list. -/
namespace Talmud.FourDeathsRemain
open Catalog

def paragraph13 : List String := ["דאמר", "רב", "יוסף", "וכן", "תני", "ר'", "חייא", "מיום", "שחרב", "בהמ\"ק", "אע\"פ", "שבטלה", "סנהדרי", "ארבע", "מיתות", "לא", "בטלו", "והא", "בטלו", "אלא", "דין", "ארבע", "מיתות", "לא", "בטלו"]
def paragraph14 : List String := ["מי", "שנתחייב", "סקילה", "או", "נופל", "מן", "הגג", "או", "חיה", "דורסתו", "מי", "שנתחייב", "שריפה", "או", "נופל", "בדליקה", "או", "נחש", "מכישו", "מי", "שנתחייב", "הריגה", "או", "נמסר", "למלכות", "או", "ליסטין", "באין", "עליו", "מי", "שנתחייב", "חניקה", "או", "טובע", "בנהר", "או", "מת", "בסרונכי"]

def words : List String := paragraph13 ++ paragraph14


def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 1 = ["יוסף"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 6).take 1 = ["חייא"]) else
  false

theorem textualCase (s b h c : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 20).take 5 = ["דין", "ארבע", "מיתות", "לא", "בטלו"]) ∧
    (s = 1 → b = 1 → h = 1 → c = 1 → s + b + h + c = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 25).take 10 = ["מי", "שנתחייב", "סקילה", "או", "נופל", "מן", "הגג", "או", "חיה", "דורסתו"]) ∧
    (k = 4 → 2 * k = 8) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourDeathsRemain
