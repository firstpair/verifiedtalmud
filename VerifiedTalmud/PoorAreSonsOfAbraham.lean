import VerifiedTalmud.Catalog
/-! 91a:19–20. Rates are given as numbers (1 lower, 2 full). On the lenient reading a poor person receives less for humiliation than a person of standing. Rabbi Akiva views even the poor of Israel as freemen who lost their property and gives them the full rate; his disagreement shows that the first tanna gave them less. -/
namespace Talmud.PoorAreSonsOfAbraham
open Catalog

def paragraph19 : List String := ["הכל", "לפי", "כבודו", "[וכו']:", "איבעיא", "להו", "תנא", "קמא", "לקולא", "קאמר", "או", "לחומרא", "קאמר", "לקולא", "קאמר", "דאיכא", "עני", "דלא", "בעי", "למשקל", "כולי", "האי", "או", "דלמא", "לחומרא", "קאמר", "דאיכא", "עשיר", "דבעי", "למיתב", "ליה", "טפי"]
def paragraph20 : List String := ["תא", "שמע", "מדקאמר", "ר'", "עקיבא", "אפילו", "עניים", "שבישראל", "רואין", "אותן", "כאילו", "הן", "בני", "חורין", "שירדו", "מנכסיהם", "שהם", "בני", "אברהם", "יצחק", "ויעקב", "שמע", "מינה", "תנא", "קמא", "לקולא", "קאמר", "ש\"מ:"]

def words : List String := paragraph19 ++ paragraph20
abbrev humiliationRate (akivaView poor : Bool) : Nat := if poor && !akivaView then 1 else 2
abbrev sage : Person := «rabbi-akiva»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 36).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 7 = ["תנא", "קמא", "לקולא", "קאמר", "או", "לחומרא", "קאמר"]) ∧
    (humiliationRate false true = 1 ∧ humiliationRate false false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 37).take 9 = ["אפילו", "עניים", "שבישראל", "רואין", "אותן", "כאילו", "הן", "בני", "חורין"]) ∧
    (sage = «rabbi-akiva» ∧ humiliationRate true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PoorAreSonsOfAbraham
