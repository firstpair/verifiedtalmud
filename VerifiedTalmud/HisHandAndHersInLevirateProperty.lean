import VerifiedTalmud.Catalog
/-! 39a:1–2. The first flag marks property that fell to her while her husband was alive, the second Abaye’s view. For Abaye the levir’s hand is like hers. If the property fell to her while she was under her husband, all agree that his hand is stronger. -/
namespace Talmud.HisHandAndHersInLevirateProperty
open Catalog

def paragraph1 : List String := ["וקסבר", "אביי", "ידו", "כידה"]
def paragraph2 : List String := ["א\"ל", "רבא", "אי", "דנפלי", "לה", "כשהיא", "תחתיו", "דבעל", "דכ\"ע", "לא", "פליגי", "דידו", "עדיפא", "מידה"]

def words : List String := paragraph1 ++ paragraph2
abbrev hisHandStronger (fellDuringMarriage followsAbaye : Bool) := fellDuringMarriage || !followsAbaye

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["וקסבר", "אביי"]) else
  if p = «rava» then decide ((words.drop 5).take 2 = ["רבא", "אי"]) else
  false

theorem textualCase (f a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["וקסבר", "אביי", "ידו", "כידה"]) ∧
    (hisHandStronger f a = false ↔ (f = false ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> decide

theorem consequence (a f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 3 = ["דידו", "עדיפא", "מידה"]) ∧
    (hisHandStronger true a = true ∧ hisHandStronger f false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> decide

end Talmud.HisHandAndHersInLevirateProperty
