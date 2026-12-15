import VerifiedTalmud.Catalog
/-! 70b:11–13. The first flag marks a sale completed by an act that desecrates Shabbat, the second Shabbat. The buyer told him to pick a fig from his tree, so the sale and the capital sin coincide and he is exempt. The first flag marks an animal thrown into the buyer’s courtyard, the second that it was thrown from the public domain. The acquisition coincides with carrying on Shabbat. -/
namespace Talmud.ThiefSellingOnShabbatExempt
open Catalog

def paragraph11 : List String := ["אמר", "רמי", "בר", "חמא", "כי", "תניא", "ההיא", "דפטור", "באומר", "לו", "עקוץ", "(לך)", "תאינה", "מתאינתי", "ותיקני", "לי", "גניבותיך"]
def paragraph12 : List String := ["אמרי", "וכיון", "דכי", "תבע", "ליה", "קמן", "בדינא", "לא", "אמרינן", "ליה", "זיל", "שלים", "דמחייב", "בנפשו", "הוא", "הא", "מכירה", "נמי", "לאו", "מכירה", "היא"]
def paragraph13 : List String := ["אלא", "אמר", "רב", "פפא", "באומר", "לו", "זרוק", "גניבותיך", "לחצרי", "ותיקני", "לי", "גניבותיך"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev exemptFourfold (acquiredByShabbatAct onShabbat : Bool) : Bool := acquiredByShabbatAct && onShabbat
abbrev pappaExempt (thrownIntoCourtyard fromPublic : Bool) : Bool := thrownIntoCourtyard && fromPublic

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  if p = «rav-pappa» then decide ((words.drop 38).take 4 = ["אלא", "אמר", "רב", "פפא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 12).take 5 = ["תאינה", "מתאינתי", "ותיקני", "לי", "גניבותיך"]) ∧
    (exemptFourfold true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 38).take 9 = ["אלא", "אמר", "רב", "פפא", "באומר", "לו", "זרוק", "גניבותיך", "לחצרי"]) ∧
    (pappaExempt true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThiefSellingOnShabbatExempt
