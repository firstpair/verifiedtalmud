import VerifiedTalmud.Catalog
/-! 5b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.EarAndHearing
open Catalog

def words : List String := ["אלא", "מה", "טעם", "משופות", "כיתידות", "שאם", "ישמע", "אדם", "דבר", "שאינו", "הגון", "יניח", "אצבעותיו", "באזניו", "תנא", "דבי", "רבי", "ישמעאל", "מפני", "מה", "אוזן", "כולה", "קשה", "והאליה", "רכה", "שאם", "ישמע", "אדם", "דבר", "שאינו", "הגון", "יכוף", "אליה", "לתוכה", "ת\"ר", "אל", "ישמיע", "אדם", "לאזניו", "דברים", "בטלים", "מפני", "שהן", "נכוות", "תחלה", "לאיברים"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yishmael-b-elisha» then atWords ["רבי", "ישמעאל"] else
  []

theorem premise :
    witness «rabbi-yishmael-b-elisha» = [16] ∧
    atWords ["מפני", "מה", "אוזן", "כולה", "קשה", "והאליה", "רכה"] = [18] ∧
    atWords ["יכוף", "אליה", "לתוכה"] = [31] := by decide

theorem analysis :
    witness «rabbi-yishmael-b-elisha» = [16] ∧
    atWords ["שאם", "ישמע", "אדם", "דבר", "שאינו", "הגון"] = [5, 25] ∧
    atWords ["יניח", "אצבעותיו", "באזניו"] = [11] ∧
    atWords ["יכוף", "אליה", "לתוכה"] = [31] := by decide

end Talmud.EarAndHearing
