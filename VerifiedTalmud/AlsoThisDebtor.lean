import VerifiedTalmud.Catalog
/-! 4b:4. In the objection about Rabbi Shimon ben Elazar’s wording, if the three-dinar case requires an oath, “this one too” would extend the obligation from the two-dinar case. With the present oath affirmed, the proposed inclusive wording fails the model’s test exactly if the earlier case is exempt. This models the objection, without deriving law from the missing word alone. -/
namespace Talmud.AlsoThisDebtor
open Catalog

def words : List String := ["אי", "הכי", "רשב\"א", "אומר", "הואיל", "והודה", "מקצת", "הטענה", "ישבע", "אף", "זה", "ישבע", "מבעי", "ליה"]

def alsoFits (two three : Bool) := two && three

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 2).take 1 = ["רשב\"א"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 4).take 5 = ["הואיל", "והודה", "מקצת", "הטענה", "ישבע"] ∧
     (words.drop 9).take 5 = ["אף", "זה", "ישבע", "מבעי", "ליה"]) ∧
    (alsoFits t true = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 0).take 4 = ["אי", "הכי", "רשב\"א", "אומר"] ∧
     (words.drop 9).take 5 = ["אף", "זה", "ישבע", "מבעי", "ליה"]) ∧
    (alsoFits t true = false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AlsoThisDebtor
