import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 41a:3–4. Rabbi Yehuda ben Beteira requires waiting for the brother to act by ḥalitza or levirate marriage. The flags track that act and the widow’s death. The same teaching allows marriage to the betrothed after the widow’s death even if the brother has not acted. -/
namespace Talmud.WaitUntilYourBrotherActs
open Catalog

def paragraph3 : List String := ["שומרת", "יבם", "שקידש", "אחיו", "את", "אחותה", "משום", "רבי", "יהודה", "בן", "בתירא", "אמרו", "אומרים", "לו", "המתן", "עד", "שיעשה", "אחיך", "מעשה"]
def paragraph4 : List String := ["חלץ", "לה", "אחיו", "או", "כנסה", "יכנוס", "את", "אשתו", "מתה", "היבמה", "יכנוס", "את", "אשתו", "מת", "יבם", "יוציא", "את", "אשתו", "בגט", "ואשת", "אחיו", "בחליצה:"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayMarryWife (brotherActed yevamaDied : Bool) : Bool := brotherActed || yevamaDied

def inPassage (p : Person) : Bool :=
  if p = «yehuda-ben-beteira-unspecified» then decide ((words.drop 7).take 4 = ["רבי", "יהודה", "בן", "בתירא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «yehuda-ben-beteira-unspecified» = true ∧
     (words.drop 12).take 7 = ["אומרים", "לו", "המתן", "עד", "שיעשה", "אחיך", "מעשה"]) ∧
    (mayMarryWife false false = false ∧ mayMarryWife true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b : Bool) :
    (inPassage «yehuda-ben-beteira-unspecified» = true ∧
     (words.drop 27).take 5 = ["מתה", "היבמה", "יכנוס", "את", "אשתו"]) ∧
    (mayMarryWife b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WaitUntilYourBrotherActs
