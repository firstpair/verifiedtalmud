import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NoticeDelay
open Catalog

/- SOURCE: Kiddushin 59a:4–5.
MODELING: Compare the Gemara’s replies to two objections about agents acting for themselves. Risk is what the agent feared. A hypothetical rival time is not a claim that a rival actually appeared. No general permission is inferred. -/

def narrative (agent : Person) (available : Prop) (rival delay : Nat) :=
  (agent = «ravin-the-pious» ∨ agent = «rav») ∧
  ¬ available ∧ 0 < rival ∧ rival < delay

def attribution5 : List String := ["רבה", "בר", "בר", "חנה", "יהיב", "ליה", "זוזי", "לרב", "אמר", "זבנה", "ניהלי", "להאי", "ארעא", "אזל", "זבנה", "לנפשיה", "והתניא", "מה", "שעשה", "עשוי", "אלא", "שנהג", "בו", "מנהג", "רמאות", "באגא", "דאלימי", "הוה", "ליה", "לרב", "נהגי", "ביה", "כבוד", "לרבה", "בר", "בר", "חנה", "לא", "נהגי", "ביה", "כבוד", "איבעי", "ליה", "לאודועי", "סבר", "אדהכי", "והכי", "אתא", "איניש", "אחרינא", "זבין", "לה"]

def participant (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((attribution5.drop 0).take 5 = ["רבה", "בר", "בר", "חנה", "יהיב"]) else
  false

theorem samePattern (p : Prop) (r d : Nat) :
    (participant «rabbah-bar-bar-chanah» = true) ∧
    (narrative «ravin-the-pious» p r d ↔ narrative «rav» p r d) := by
  refine ⟨by decide, ?_⟩
  simp [narrative]

theorem delay (p : Prop) (d : Nat) :
    (∃ r, narrative «ravin-the-pious» p r d) ↔ ¬ p ∧ 2 ≤ d := by
  constructor
  · rintro ⟨r,_,h,lo,hi⟩
    exact ⟨h,by omega⟩
  · rintro ⟨h,t⟩
    exact ⟨1,Or.inl rfl,h,by decide,by omega⟩

theorem neitherAlone (r d : Nat) (h : 0 < r) (k : r < d) :
    (participant «rabbah-bar-bar-chanah» = true) ∧
    (narrative «ravin-the-pious» False r d ∧
    ¬ narrative «rav» True r d ∧ ¬ narrative «rav» False d r) := by
  refine ⟨by decide, ?_⟩
  refine ⟨⟨Or.inl rfl,id,h,k⟩,fun a => a.2.1 trivial,?_⟩
  exact fun a => Nat.lt_asymm k a.2.2.2

theorem largerWindow {a : Person} {p : Prop} {r d e : Nat}
    (h : narrative a p r d) (later : d ≤ e) : (participant «rabbah-bar-bar-chanah» = true) ∧
    (narrative a p r e) := by
  refine ⟨by decide, ?_⟩
  exact ⟨h.1,h.2.1,h.2.2.1,Nat.lt_of_lt_of_le h.2.2.2 later⟩

end Talmud.NoticeDelay
