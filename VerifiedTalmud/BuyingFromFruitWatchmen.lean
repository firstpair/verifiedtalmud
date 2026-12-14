import VerifiedTalmud.Catalog
/-! 119a:2–3. The first flag marks a seller who guards the fruit and the second that he holds a share in the land. The rule against buying from guards applies only to one with no share in the land. The buyer, written only as Rav, is left unnamed. The first flag marks watchmen sitting and selling and the second that the baskets and scales are before them. Then the sale is open and one may buy. -/
namespace Talmud.BuyingFromFruitWatchmen
open Catalog

def paragraph2 : List String := ["ולא", "משומרי", "פירות", "כו':", "רב", "זבין", "שבישתא", "מאריסא", "א\"ל", "אביי", "והא", "תנן", "ולא", "משומרי", "פירות", "עצים", "ופירות", "א\"ל", "ה\"מ", "בשומר", "דלית", "ליה", "בגופא", "דארעא", "מידי", "אבל", "אריס", "דאית", "ליה", "בגוויה", "אימא", "מדנפשיה", "קא", "מזבין"]
def paragraph3 : List String := ["ת\"ר", "שומרי", "פירות", "לוקחין", "מהן", "כשהן", "יושבין", "ומוכרין", "והסלין", "לפניהם", "וטורטני", "לפניהם", "וכולן", "שאמרו", "הטמן", "אסור", "לוקחין", "מהן", "מפתח", "הגינה", "אבל", "לא", "מאחורי", "הגינה"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayBuyFromGuard (fromGuard hasShareInLand : Bool) := !fromGuard || hasShareInLand
abbrev mayBuyOpenly (seatedSelling basketsBefore : Bool) := seatedSelling && basketsBefore

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 3 = ["אביי", "והא", "תנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 19).take 6 = ["בשומר", "דלית", "ליה", "בגופא", "דארעא", "מידי"]) ∧
    (mayBuyFromGuard true s = s ∧ mayBuyFromGuard false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 37).take 5 = ["לוקחין", "מהן", "כשהן", "יושבין", "ומוכרין"]) ∧
    (mayBuyOpenly true b = b ∧ mayBuyOpenly false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BuyingFromFruitWatchmen
