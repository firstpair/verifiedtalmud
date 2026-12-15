import VerifiedTalmud.Catalog
/-! 38a:2–3. The first flag marks the holy tongue, the second Rabbi Yehuda’s view. The Rabbis compare “so shall you bless” with the blessing at Mount Gerizim, two verses. He needs no comparison: the word “so” itself requires these very words, one verse; both views require the holy tongue. -/
namespace Talmud.PriestlyBlessingInTheHolyTongue
open Catalog

def paragraph2 : List String := ["גמ׳", "תנו", "רבנן", "(במדבר", "ו,", "כג)", "כה", "תברכו", "בלשון", "הקודש", "אתה", "אומר", "בלשון", "הקודש", "או", "אינו", "אלא", "בכל", "לשון", "נאמר", "כאן", "כה", "תברכו", "ונאמר", "להלן", "(דברים", "כז,", "יב)", "אלה", "יעמדו", "לברך", "את", "העם", "מה", "להלן", "בלשון", "הקודש", "אף", "כאן", "בלשון", "הקודש"]
def paragraph3 : List String := ["רבי", "יהודה", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "כה", "עד", "שיאמרו", "בלשון", "הזה"]

def words : List String := paragraph2 ++ paragraph3
abbrev versesUsed (followsYehuda : Bool) : Nat := if followsYehuda then 1 else 2
abbrev validBlessing (holyTongue followsYehuda : Bool) : Bool := holyTongue

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 41).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 4 = ["כה", "תברכו", "בלשון", "הקודש"]) ∧
    (versesUsed false = 2 ∧ validBlessing true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 41).take 9 = ["רבי", "יהודה", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "כה"]) ∧
    (versesUsed true = 1 ∧ validBlessing false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestlyBlessingInTheHolyTongue
