import VerifiedTalmud.Catalog
/-! 45b:12. Record the relation stated in the exposition of the verse. The linguistic note explains the word for building as braiding. The relation between the two persons stays one-directional. -/
namespace Talmud.EveBroughtToAdam
open Catalog

def words : List String := ["ואידך", "ההוא", "מבעי", "ליה", "לכדריש", "לקיש", "דאמר", "ריש", "לקיש", "משום", "ר\"ש", "בן", "מנסיא", "ויבן", "ה'", "[אלהים]", "את", "הצלע", "אשר", "לקח", "מן", "האדם", "לאשה", "ויביאה", "אל", "האדם", "מלמד", "שקלעה", "הקב\"ה", "לחוה", "והביאה", "אצל", "אדם", "הראשון", "שכן", "בכרכי", "הים", "קורין", "לקלעיתא", "בנייתא"]

abbrev broughtTo (p : Person) : Option Person := if p = «eve» then some «adam» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 2 = ["ריש", "לקיש"]) else
  if p = «eve» then decide ((words.drop 29).take 1 = ["לחוה"]) else
  if p = «adam» then decide ((words.drop 32).take 2 = ["אדם", "הראשון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «eve» = true ∧
     inPassage «adam» = true ∧
     (words.drop 29).take 5 = ["לחוה", "והביאה", "אצל", "אדם", "הראשון"]) ∧
    (broughtTo «eve» = some «adam») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «eve» = true ∧
     inPassage «adam» = true ∧
     (words.drop 34).take 6 = ["שכן", "בכרכי", "הים", "קורין", "לקלעיתא", "בנייתא"]) ∧
    (broughtTo «adam» = none ∧ broughtTo «eve» ≠ broughtTo «adam») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EveBroughtToAdam
