import VerifiedTalmud.Catalog
/-! 10b:8–9. The first flag marks damage that happened only with the last man’s action, the second that the others could have prevented it. The flags mark damage by the body and damage by force. Where the body breaks, the force breaks too. -/
namespace Talmud.ForceAsTheBody
open Catalog

def paragraph8 : List String := ["פשיטא"]
def paragraph9 : List String := ["מהו", "דתימא", "כחו", "לאו", "כגופו", "דמי", "קמ\"ל", "דכחו", "כגופו", "דמי", "דכל", "היכא", "דגופו", "תבר", "כחו", "נמי", "תבר"]

def words : List String := paragraph8 ++ paragraph9
abbrev lastAloneLiable (brokeOnlyWithHim othersCouldPrevent : Bool) := brokeOnlyWithHim && !othersCouldPrevent
abbrev liableFor (byBody byForce : Bool) := byBody || byForce

theorem textualCase (b o : Bool) :
    ((words.drop 0).take 1 = ["פשיטא"]) ∧
    (lastAloneLiable b o = true ↔ (b = true ∧ o = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases o <;> decide

theorem consequence (b f : Bool) :
    ((words.drop 8).take 3 = ["דכחו", "כגופו", "דמי"]) ∧
    (liableFor false true = true ∧ (liableFor b f = false ↔ (b = false ∧ f = false))) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

end Talmud.ForceAsTheBody
