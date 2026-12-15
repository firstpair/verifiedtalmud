import VerifiedTalmud.Catalog
/-! 17a:17. The first flag marks a knife he notched, the second that he sent it to Eretz Yisrael to ask. He notched knives in different ways and sent each to ask whether it was fit. The first flag marks a notch that makes the blade like a saw, the second a notched knife. They answered: we learned “like the saw”, so such a knife is unfit for slaughter. -/
namespace Talmud.NotchedKnivesSentToTheLand
open Catalog

def words : List String := ["חוץ", "ממגל", "קציר", "והמגירה:", "אבוה", "דשמואל", "פגם", "ושדר", "פגם", "ושדר", "שלחו", "ליה", "כמגירה", "שנינו"]

abbrev sentToAsk (notched asked : Bool) : Bool := notched && asked
abbrev unfitKnife (likeSaw notched : Bool) : Bool := likeSaw && notched

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 4).take 2 = ["אבוה", "דשמואל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 6).take 4 = ["פגם", "ושדר", "פגם", "ושדר"]) ∧
    (sentToAsk true a = a ∧ sentToAsk false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (n : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 12).take 2 = ["כמגירה", "שנינו"]) ∧
    (unfitKnife true n = n ∧ unfitKnife false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NotchedKnivesSentToTheLand
