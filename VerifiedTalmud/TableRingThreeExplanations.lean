import VerifiedTalmud.Catalog
/-! 57b:10–12. On the first reading no child calls for the ring inside. On the second, in that same setting, it goes inside only with an attendant. Given an attendant and no child, the first two readings now agree. The third puts the ring outside by day and inside at night. -/
namespace Talmud.TableRingThreeExplanations
open Catalog

def paragraph10 : List String := ["והא", "תניא", "טבעתו", "מבפנים", "לא", "קשיא", "הא", "דאיכא", "ינוקא", "הא", "דליכא", "ינוקא"]
def paragraph11 : List String := ["ואי", "בעית", "אימא", "הא", "והא", "דליכא", "ינוקא", "ולא", "קשיא", "הא", "דאיכא", "שמעא", "הא", "דליכא", "שמעא"]
def paragraph12 : List String := ["ואי", "בעית", "אימא", "הא", "והא", "דאיכא", "שמעא", "ולא", "קשיא", "הא", "ביממא", "הא", "בליליא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
inductive Reading where
  | child | servant | hour
  deriving DecidableEq
def outsideRing (reading : Reading) (child attendant daytime : Bool) :=
  match reading with
  | .child => child
  | .servant => !attendant
  | .hour => daytime

theorem textualCase (a day : Bool) :
    ((words.drop 2).take 2 = ["טבעתו", "מבפנים"] ∧
     (words.drop 6).take 6 = ["הא", "דאיכא", "ינוקא", "הא", "דליכא", "ינוקא"] ∧
     (words.drop 21).take 6 = ["הא", "דאיכא", "שמעא", "הא", "דליכא", "שמעא"]) ∧
    (outsideRing .child false a day ≠ outsideRing .servant false a day ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases day <;> decide

theorem consequence (d : Bool) :
    ((words.drop 30).take 4 = ["הא", "והא", "דאיכא", "שמעא"] ∧
     (words.drop 36).take 4 = ["הא", "ביממא", "הא", "בליליא"]) ∧
    ((outsideRing .child false true d = outsideRing .servant false true d) ∧ (outsideRing .hour false true d = outsideRing .servant false true d ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TableRingThreeExplanations
