import VerifiedTalmud.Catalog
/-! 142a:8. The flags record a commanded errand and a place of established danger. The first states Rabbi Elazar’s rule. The reply limits the rule, with the verse about Samuel’s fear of Saul as support. -/
namespace Talmud.MitzvaEmissariesFixedDanger
open Catalog

def words : List String := ["והאמר", "רבי", "אלעזר", "שלוחי", "מצוה", "אינן", "נזוקים", "לא", "בהליכתן", "ולא", "בחזרתן", "סולם", "רעוע", "הוה", "ומקום", "דקבוע", "היזקא", "שאני", "דכתיב", "(שמואל", "א", "טז,", "ב)", "ויאמר", "שמואל", "איך", "אלך", "ושמע", "שאול", "והרגני"]

abbrev safe (errand fixedDanger : Bool) := errand && !fixedDanger

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  if p = «samuel-(prophet)» then decide ((words.drop 24).take 1 = ["שמואל"]) else
  if p = «king-saul» then decide ((words.drop 28).take 1 = ["שאול"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 3).take 8 = ["שלוחי", "מצוה", "אינן", "נזוקים", "לא", "בהליכתן", "ולא", "בחזרתן"]) ∧
    (safe true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 11).take 7 = ["סולם", "רעוע", "הוה", "ומקום", "דקבוע", "היזקא", "שאני"]) ∧
    (safe e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MitzvaEmissariesFixedDanger
