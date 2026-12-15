import VerifiedTalmud.Catalog
/-! 25a:17–19. The first flag marks a ritual matter, the second a doubt. Redemption of a son is a monetary matter, so the doubt is resolved leniently. Rabbi Yehoshua is the Tanna Rabbi Yehoshua ben Ḥananya. A firstborn animal involves prohibitions of shearing and labor, and the woman’s state is a matter of impurity; both are ritual, so the doubt is resolved stringently. -/
namespace Talmud.DoubtfulSacMoneyAndPurity
open Catalog

def paragraph17 : List String := ["מי", "סברת", "רבי", "יהושע", "מפשט", "פשיט", "ליה", "רבי", "יהושע", "ספוקי", "מספקא", "ליה", "ואזיל", "הכא", "לחומרא", "והכא", "לחומרא"]
def paragraph18 : List String := ["גבי", "אשה", "דממונא", "הוא", "ספק", "ממונא", "לקולא"]
def paragraph19 : List String := ["גבי", "בהמה", "דאיסורא", "הוא", "דאיכא", "לגבי", "גיזה", "ועבודה", "ספק", "איסורא", "לחומרא", "ה\"נ", "גבי", "אשה", "ספק", "טומאה", "לחומרא"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev doubtStringent (ritual doubtful : Bool) : Bool := ritual && doubtful

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 21).take 3 = ["ספק", "ממונא", "לקולא"]) ∧
    (doubtStringent false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 32).take 3 = ["ספק", "איסורא", "לחומרא"]) ∧
    (doubtStringent true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DoubtfulSacMoneyAndPurity
