import VerifiedTalmud.Catalog
/-! 78a:18. In this case Rabbi requires a declaration. Rabbi Shimon ben Elazar also requires taking the document back and handing it over again. They differ precisely when the declaration is made but the renewed transfer is incomplete. Taking the document back and returning it still leaves the declaration necessary under either opinion. -/
namespace Talmud.AwakeningAndRedelivery
open Catalog

def words : List String := ["נתנו", "בידה", "והיא", "ישנה", "ניעורה", "וקוראה", "והרי", "הוא", "גיטה", "אינו", "גט", "עד", "שיאמר", "לה", "הא", "גיטיך", "דברי", "רבי", "רבי", "שמעון", "בן", "אלעזר", "אומר", "עד", "שיטלנו", "הימנה", "ויחזור", "ויתננו", "לה", "ויאמר", "לה", "הא", "גיטיך"]

def delivered (strict states takes returns : Bool) := states && (!strict || (takes && returns))

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 16).take 2 = ["דברי", "רבי"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 18).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (s t r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 0).take 4 = ["נתנו", "בידה", "והיא", "ישנה"] ∧
     (words.drop 11).take 5 = ["עד", "שיאמר", "לה", "הא", "גיטיך"] ∧
     (words.drop 23).take 10 = ["עד", "שיטלנו", "הימנה", "ויחזור", "ויתננו", "לה", "ויאמר", "לה", "הא", "גיטיך"]) ∧
    (delivered false s t r ≠ delivered true s t r ↔ s = true ∧ (t = false ∨ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> cases r <;> decide

theorem consequence (strict s t r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 26).take 7 = ["ויחזור", "ויתננו", "לה", "ויאמר", "לה", "הא", "גיטיך"]) ∧
    (delivered strict s true true = s ∧ delivered strict false t r = false) := by
  refine ⟨by decide, ?_⟩
  cases strict <;> cases s <;> cases t <;> cases r <;> decide

end Talmud.AwakeningAndRedelivery
