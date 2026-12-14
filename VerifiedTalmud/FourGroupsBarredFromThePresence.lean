import VerifiedTalmud.Catalog
/-! 42a:4–6. Count scoffers, flatterers, liars and slanderers as one each. Each flag marks membership in one of the four groups. -/
namespace Talmud.FourGroupsBarredFromThePresence
open Catalog

def paragraph4 : List String := ["א\"ר", "ירמיה", "בר", "אבא", "ארבע", "כיתות", "אין", "מקבלות", "פני", "שכינה", "כת", "ליצים", "וכת", "חניפים", "וכת", "שקרים", "וכת", "מספרי", "לשון", "הרע"]
def paragraph5 : List String := ["כת", "ליצים", "דכתיב", "(הושע", "ז,", "ה)", "משך", "ידו", "את", "לוצצים", "כת", "חניפים", "דכתיב", "(איוב", "יג,", "טז)", "כי", "לא", "לפניו", "חנף", "יבא", "כת", "שקרים", "דכתי'", "(תהלים", "קא,", "ז)", "דובר", "שקרים", "לא", "יכון", "לנגד", "עיני"]
def paragraph6 : List String := ["כת", "מספרי", "לשון", "הרע", "דכתיב", "(תהלים", "ה,", "ה)", "כי", "לא", "אל", "חפץ", "רשע", "אתה", "לא", "יגורך", "רע", "צדיק", "אתה", "ה'", "לא", "יגור", "במגורך", "רע"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev greets (scoffer flatterer liar slanderer : Bool) := !(scoffer || flatterer || liar || slanderer)

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 1).take 4 = ["ירמיה", "בר", "אבא", "ארבע"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 4).take 6 = ["ארבע", "כיתות", "אין", "מקבלות", "פני", "שכינה"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s f l g : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 10).take 10 = ["כת", "ליצים", "וכת", "חניפים", "וכת", "שקרים", "וכת", "מספרי", "לשון", "הרע"]) ∧
    (greets s f l g = true ↔ s = false ∧ f = false ∧ l = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> cases l <;> cases g <;> decide

end Talmud.FourGroupsBarredFromThePresence
