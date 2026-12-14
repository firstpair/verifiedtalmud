import VerifiedTalmud.Catalog
/-! 63a:3–4. The second flag marks a rule requiring mouth and heart to agree. Rabba is taken as Rabba bar Naḥmani. That teaching requires agreement between mouth and heart. -/
namespace Talmud.MouthAndHeartInSlaughter
open Catalog

def paragraph3 : List String := ["אמר", "רבה", "לא", "לעולם", "קסברי", "אחרים", "ישנה", "לשחיטה", "מתחלה", "ועד", "סוף", "והכא", "במאי", "עסקינן", "כגון", "שגמר", "בלבו", "לתרווייהו", "בין", "למולין", "בין", "לערלים", "והוציא", "בפיו", "לערלים", "ולא", "הספיק", "לומר", "למולין", "עד", "שנגמרה", "שחיטה", "בערלים", "ובהא", "פליגי", "דר\"מ", "סבר", "לא", "בעינן", "פיו", "ולבו", "שוים", "ורבנן", "סברי", "בעינן", "פיו", "ולבו", "שוים"]
def paragraph4 : List String := ["וקסבר", "ר'", "מאיר", "לא", "בעינן", "פיו", "ולבו", "שוין", "ורמינהו", "המתכוין", "לומר", "תרומה", "ואמר", "מעשר", "מעשר", "ואמר", "תרומה", "או", "שאיני", "נכנס", "לבית", "זה", "ואמר", "לזה", "שאיני", "נהנה", "לזה", "ואמר", "לזה", "לא", "אמר", "כלום", "עד", "שיהו", "פיו", "ולבו", "שוין"]

def words : List String := paragraph3 ++ paragraph4
abbrev takesEffect (mouthMatchesHeart requireMatch : Bool) := mouthMatchesHeart || !requireMatch

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rabbi-meir» then decide ((words.drop 50).take 1 = ["מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 37).take 4 = ["לא", "בעינן", "פיו", "ולבו"]) ∧
    (takesEffect m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 77).take 8 = ["לא", "אמר", "כלום", "עד", "שיהו", "פיו", "ולבו", "שוין"]) ∧
    (takesEffect m true = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MouthAndHeartInSlaughter
