import VerifiedTalmud.Catalog
/-! 47b:11–13. One brought a lamb from the pasture and slaughtered it as the daily offering on a Festival. The flags: it is a lamb, a firstborn, a tithe. “A lamb”, not a firstborn; “one”, not a tithe. The flags: it is a lamb, a firstborn, a tithe. -/
namespace Talmud.ALambNotAFirstborn
open Catalog

def paragraph11 : List String := ["א\"ל", "והא", "את", "הוא", "דאמרת", "בעאי", "מיניה", "מרב", "חסדא", "ואמרי", "לה", "בעאי", "מיניה", "מרב", "הונא", "הביא", "שה", "מאפר", "ושחטו", "תמיד", "ביו\"ט", "מהו"]
def paragraph12 : List String := ["ואת", "אמרת", "לן", "(אמר", "לי)", "עלה", "שה", "ולא", "הבכור"]
def paragraph13 : List String := ["אחת", "ולא", "מעשר"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev fitForTamid (lamb firstborn tithe : Bool) : Bool := lamb && !firstborn && !tithe

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 7).take 2 = ["מרב", "חסדא"]) else
  if p = «rav-huna» then decide ((words.drop 13).take 2 = ["מרב", "הונא"]) else
  false

theorem textualCase (f t : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 15).take 7 = ["הביא", "שה", "מאפר", "ושחטו", "תמיד", "ביו\"ט", "מהו"]) ∧
    (fitForTamid true false false = true ∧ fitForTamid false f t = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

theorem consequence (l f t : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 31).take 3 = ["אחת", "ולא", "מעשר"]) ∧
    (fitForTamid l true t = false ∧ fitForTamid l f true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> cases t <;> decide

end Talmud.ALambNotAFirstborn
