import VerifiedTalmud.Catalog
/-! 101b:10–11. Let e be the time of the event and g the giving of the Torah on one timeline. A prohibition in force from e covers every time covered from g. Rav Ashi denies that the Torah was given in stages. If the prohibition starts only at the giving, the earlier event itself falls outside it. -/
namespace Talmud.ProhibitionFromTheEvent
open Catalog

def paragraph10 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "מההיא", "שעתא", "ליתסר"]
def paragraph11 : List String := ["אמר", "ליה", "וכי", "תורה", "פעמים", "פעמים", "ניתנה", "ההוא", "שעתא", "לאו", "שעת", "מעשה", "הואי", "ולא", "שעת", "מתן", "תורה", "הואי"]

def words : List String := paragraph10 ++ paragraph11
def bound (start t : Nat) := start ≤ t

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 3).take 3 = ["אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 1 = ["אשי"]) else
  false

theorem textualCase (e g t : Nat) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 8).take 3 = ["מההיא", "שעתא", "ליתסר"]) ∧
    (e ≤ g → bound g t → bound e t) := by
  refine ⟨by decide, ?_⟩
  unfold bound
  omega

theorem consequence (e g : Nat) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 18).take 11 = ["ההוא", "שעתא", "לאו", "שעת", "מעשה", "הואי", "ולא", "שעת", "מתן", "תורה", "הואי"]) ∧
    (e < g → ¬ bound g e) := by
  refine ⟨by decide, ?_⟩
  unfold bound
  omega

end Talmud.ProhibitionFromTheEvent
