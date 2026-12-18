import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 104a:7–8. The first flag says the ḥalitza was conducted by a single judge, the second that an anonymous baraita validates the other irregularities (a slipper, night). Shmuel mocked him for acting as a lone judge, whatever else he did. An anonymous baraita validates a slipper, and another validates ḥalitza at night, so with a proper court of three nothing would remain to object to. -/
namespace Talmud.SlipperAloneAndAtNight
open Catalog

def paragraph7 : List String := ["רבה", "בר", "חייא", "קטוספאה", "עבד", "עובדא", "במוק", "וביחידי", "ובלילה", "אמר", "שמואל", "כמה", "רב", "גובריה", "דעביד", "כיחידאה"]
def paragraph8 : List String := ["מאי", "קשיא", "אי", "מוק", "סתמא", "תניא", "אי", "לילה", "סתמא", "תניא"]

def words : List String := paragraph7 ++ paragraph8
abbrev objection (alone anonymouslyValidated : Bool) : Bool := alone || !anonymouslyValidated

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 3 = ["אמר", "שמואל", "כמה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabba-b-hiyya-ketosfaa» then decide ((paragraph7.drop 0).take 4 = ["רבה", "בר", "חייא", "קטוספאה"]) else
  false

theorem textualCase (v : Bool) :
    (participant «rabba-b-hiyya-ketosfaa» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 5 = ["כמה", "רב", "גובריה", "דעביד", "כיחידאה"]) ∧
    (objection true v = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (participant «rabba-b-hiyya-ketosfaa» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 4 = ["אי", "מוק", "סתמא", "תניא"]) ∧
    (objection false true = false ∧ objection false false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlipperAloneAndAtNight
