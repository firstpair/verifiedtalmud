import VerifiedTalmud.Catalog
/-! 35a:19–21. The first flag marks a shepherd who is a priest, the second that he expects the owner to give him the firstborn for his trouble. The first flag marks the shepherd’s own animal, the second Rabban Shimon ben Gamliel’s view; he is trusted about another’s animal but not his own. Rabbi Meir adds that one suspect in a matter neither judges nor testifies in it. -/
namespace Talmud.PriestShepherdsAndTheFirstborn
open Catalog

def paragraph19 : List String := ["רועי", "כהנים", "בי", "ישראל", "אין", "נאמנין", "מימר", "אמר", "כיון", "דקא", "טרחנא", "ביה", "לא", "שביק", "לדידי", "ויהיב", "לאחריני"]
def paragraph20 : List String := ["והוא", "הדין", "כהן", "לכהן", "דחיישינן", "לגומלין"]
def paragraph21 : List String := ["ואתא", "רבן", "שמעון", "בן", "גמליאל", "למימר", "נאמן", "הוא", "על", "של", "חבירו", "ואינו", "נאמן", "על", "של", "עצמו", "ואתא", "רבי", "מאיר", "למימר", "החשוד", "על", "הדבר", "לא", "דנו", "ולא", "מעידו"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev suspect (shepherdPriest expectsGift : Bool) := shepherdPriest && expectsGift
abbrev trustedOn (ownAnimal rsbgView : Bool) := !(ownAnimal && rsbgView)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 24).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rabbi-meir» then decide ((words.drop 40).take 3 = ["רבי", "מאיר", "למימר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 6 = ["רועי", "כהנים", "בי", "ישראל", "אין", "נאמנין"]) ∧
    (suspect true true = true ∧ suspect false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 29).take 10 = ["נאמן", "הוא", "על", "של", "חבירו", "ואינו", "נאמן", "על", "של", "עצמו"]) ∧
    (trustedOn false v = true ∧ trustedOn true true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.PriestShepherdsAndTheFirstborn
