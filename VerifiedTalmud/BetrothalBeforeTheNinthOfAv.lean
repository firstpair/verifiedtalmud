import VerifiedTalmud.Catalog
/-! 43a:19–20. The first flag marks that betrothal is permitted in the stricter period, when trade is forbidden; the second that the earlier period is more lenient, since trade is permitted. Rava infers a fortiori that betrothal is permitted in the earlier period as well. The first flag marks marriage rather than betrothal, the second the emended text. Since betrothal is permitted anyway, Rabbi Yose’s words must be read as permitting marriage. -/
namespace Talmud.BetrothalBeforeTheNinthOfAv
open Catalog

def paragraph19 : List String := ["אמר", "רבא", "וקודם", "דקודם", "נמי", "ק\"ו", "ומה", "במקום", "שאסור", "לישא", "וליתן", "מותר", "ליארס", "מקום", "שמותר", "לישא", "וליתן", "אינו", "דין", "שמותר", "ליארס"]
def paragraph20 : List String := ["לא", "תימא", "דרבי", "יוסי", "אומר", "כל", "הנשים", "יתארסו", "אלא", "אימא", "כל", "הנשים", "ינשאו"]

def words : List String := paragraph19 ++ paragraph20
abbrev aFortiori (permittedInStricter laterIsLenient : Bool) := permittedInStricter && laterIsLenient
abbrev yosePermits (marriage emended : Bool) := !marriage || emended

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 23).take 3 = ["דרבי", "יוסי", "אומר"]) else
  false

theorem textualCase (l p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 7 = ["ומה", "במקום", "שאסור", "לישא", "וליתן", "מותר", "ליארס"]) ∧
    (aFortiori true true = true ∧ aFortiori false l = false ∧ aFortiori p false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 29).take 5 = ["אלא", "אימא", "כל", "הנשים", "ינשאו"]) ∧
    (yosePermits false e = true ∧ yosePermits true true = true ∧ yosePermits true false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BetrothalBeforeTheNinthOfAv
