import VerifiedTalmud.Catalog
/-! 54a:7–10. The first flag marks an unwitting act. The second flag marks a decree penalizing the unwitting on account of the deliberate. -/
namespace Talmud.ImpureRepaymentPenalty
open Catalog

def paragraph7 : List String := ["תא", "שמע", "אכל", "תרומה", "טמאה", "משלם", "חולין", "טהורין", "שילם", "חולין", "טמאים", "מהו", "אמר", "סומכוס", "משום", "ר\"מ", "בשוגג", "תשלומיו", "תשלומין", "במזיד", "אין", "תשלומיו", "תשלומין", "וחכ\"א", "אחד", "זה", "ואחד", "זה", "תשלומיו", "תשלומין", "וחוזר", "ומשלם", "חולין", "טהורים"]
def paragraph8 : List String := ["והוינן", "בה", "במזיד", "אמאי", "אין", "תשלומיו", "תשלומין", "תבא", "עליו", "ברכה", "דאכיל", "מיניה", "מידי", "דלא", "חזי", "ליה", "בימי", "טומאתו", "וקא", "משלם", "ליה", "מידי", "דחזי", "ליה", "בימי", "טומאתו"]
def paragraph9 : List String := ["ואמר", "רבא", "ואמרי", "לה", "כדי", "חסורי", "מחסרא", "והכי", "קתני", "אכל", "תרומה", "טמאה", "משלם", "כל", "דהו", "אכל", "תרומה", "טהורה", "משלם", "חולין", "טהורים", "שילם", "חולין", "טמאין", "מהו", "סומכוס", "אומר", "משום", "ר\"מ", "בשוגג", "תשלומיו", "תשלומין", "במזיד", "אין", "תשלומיו", "תשלומין", "וחכ\"א", "אחד", "זה", "ואחד", "זה", "תשלומיו", "תשלומין", "וחוזר", "ומשלם", "חולין", "טהורין"]
def paragraph10 : List String := ["ואמר", "רב", "אחא", "בריה", "דרב", "איקא", "הכא", "בקנסו", "שוגג", "אטו", "מזיד", "איכא", "בינייהו", "(דר\"מ", "סבר", "לא", "קנסו", "שוגג", "אטו", "מזיד", "וחכ\"א", "קנסו)"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev paymentStands (unwitting followsSumkhos : Bool) := unwitting || !followsSumkhos
abbrev penalized (unwitting decree : Bool) := !unwitting || decree

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 13).take 1 = ["סומכוס"]) else
  if p = «rava» then decide ((words.drop 60).take 2 = ["ואמר", "רבא"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 109).take 4 = ["אחא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 16).take 7 = ["בשוגג", "תשלומיו", "תשלומין", "במזיד", "אין", "תשלומיו", "תשלומין"]) ∧
    (paymentStands u true = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (d : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 113).take 7 = ["הכא", "בקנסו", "שוגג", "אטו", "מזיד", "איכא", "בינייהו"]) ∧
    (penalized true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ImpureRepaymentPenalty
