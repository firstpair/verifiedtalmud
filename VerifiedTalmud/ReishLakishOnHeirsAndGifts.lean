import VerifiedTalmud.Catalog
/-! 36b:1–2. First flag: he named each heir with his field; second: he said he gave them as a gift. Reish Lakish requires both. First flag: the father sold; second: the father is alive. The father’s sale gives the buyer use while he lives; the son’s sale gives nothing until the father dies. -/
namespace Talmud.ReishLakishOnHeirsAndGifts
open Catalog

def paragraph1 : List String := ["ואמר", "ר\"ל", "לעולם", "לא", "קנה", "עד", "שיאמר", "פלוני", "ופלוני", "ירשו", "שדה", "פלונית", "ופלונית", "שנתתים", "להם", "במתנה", "וירשום"]
def paragraph2 : List String := ["ואידך", "דתנן", "הכותב", "כל", "נכסיו", "לבנו", "לאחר", "מותו", "האב", "אינו", "יכול", "למכור", "מפני", "שנתנן", "לבן", "והבן", "אינו", "יכול", "למכור", "מפני", "שהן", "ברשות", "האב", "מכר", "האב", "מכורין", "עד", "שימות", "הוא", "מכר", "הבן", "אין", "ללוקח", "כלום", "עד", "שימות", "האב"]

def words : List String := paragraph1 ++ paragraph2
abbrev acquire (namedEach saidGift : Bool) : Bool := namedEach && saidGift
abbrev buyerUses (sellerIsFather fatherAlive : Bool) : Bool := if sellerIsFather then fatherAlive else !fatherAlive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 5 = ["לעולם", "לא", "קנה", "עד", "שיאמר"]) ∧
    (acquire n false = false ∧ acquire true true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 40).take 5 = ["מכר", "האב", "מכורין", "עד", "שימות"]) ∧
    (buyerUses true a = a ∧ buyerUses false a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ReishLakishOnHeirsAndGifts
