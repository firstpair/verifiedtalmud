import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Shabbat 120a:2–5. MODEL: isolate the quantity restriction.
Rav's courtyard distinction applies to collected loads only. The
cloak question tests whether assembly of the load or carrying it
together is decisive. The vessel comparison concerns the wording
of the restriction on a second vessel in 117b:3. -/
namespace Talmud.OneVessel
open Catalog

def permits (p : Person) (single same : Bool) (n : Nat) :=
  (p = «rav-huna» ∧ (single ∨ n ≤ 3)) ∨
  (p = «rav» ∧ single = false ∧ (same ∨ n ≤ 3))

def attribution4 : List String := ["גמ׳", "והא", "תנא", "ליה.", "רישא", "ג'", "סעודות", "ותו", "לא", "אמר", "רב", "הונא", "לא", "קשיא", "כאן", "בבא", "להציל", "כאן", "בבא", "לקפל", "בא", "להציל", "מציל", "את", "כולן", "בא", "לקפל", "אינו", "מקפל", "אלא", "מזון", "ג'", "סעודות", "ר'", "אבא", "בר", "זבדא", "אמר", "רב", "אידי", "ואידי", "בבא", "לקפל", "ולא", "קשיא", "כאן", "לאותה", "חצר", "כאן", "לחצר", "אחרת", "בעי", "רב", "הונא", "בריה", "דרב", "יהושע", "פירש", "טליתו", "וקיפל", "והניח", "וקיפל", "והניח", "מאי", "כבא", "להציל", "דמי", "או", "כבא", "לקפל", "דמי"]
def attribution5 : List String := ["מדאמר", "רבא", "אטעיה", "רב", "שיזבי", "לרב", "חסדא", "ודרש", "ובלבד", "שלא", "יביא", "כלי", "שהוא", "מחזיק", "יותר", "מג'", "סעודות", "ש\"מ", "כבא", "להציל", "דמי", "ושפיר", "דמי", "א\"ל", "רב", "נחמן", "בר", "יצחק", "לרבא", "מאי", "טעותא", "אמר", "ליה", "דקתני", "ובלבד", "שלא", "יביא", "כלי", "אחר", "ויקלוט", "כלי", "אחר", "ויצרף", "כלי", "אחר", "הוא", "דלא", "אבל", "בההוא", "מנא", "כמה", "דבעי", "מציל:"]

def participant (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((attribution4.drop 34).take 3 = ["אבא", "בר", "זבדא"]) else
  if p = «rav-huna» then decide ((attribution4.drop 9).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((attribution5.drop 24).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem collecting (same : Bool) (n : Nat) :
    (participant «rebbi-abba-b-zavida» = true) ∧
    ((permits «rav-huna» false same n ↔ n ≤ 3) ∧
    (permits «rav» false same n ↔ same ∨ n ≤ 3)) := by
  refine ⟨by decide, ?_⟩
  simp [permits,show «rav-huna» ≠ «rav» by decide,show «rav» ≠ «rav-huna» by decide]

theorem test (same : Bool) (n : Nat) :
    (participant «rebbi-abba-b-zavida» = true) ∧
    ((permits «rav» false same n ∧ ¬ permits «rav-huna» false same n) ↔
    same = true ∧ 3 < n) := by
  refine ⟨by decide, ?_⟩
  rw [(collecting same n).2.1,(collecting same n).2.2]; cases same <;> simp

theorem hundred (same : Bool) :
    (participant «rebbi-abba-b-zavida» = true) ∧
    (permits «rav-huna» true same 100 ∧ (permits «rav» false same 100 ↔ same = true)) := by
  refine ⟨by decide, ?_⟩
  rw [(collecting same 100).2.2]
  exact ⟨.inl ⟨rfl,.inl rfl⟩,by simp⟩

def cloak (asker : Person) (oneLoad : Bool) (n : Nat) :=
  asker = «rav-huna-b-r-yehoshua» ∧ permits «rav-huna» oneLoad false n

theorem dilemma (n : Nat) :
    (participant «rav-huna» = true) ∧
    ((cloak «rav-huna-b-r-yehoshua» true n ∧ ¬ cloak «rav-huna-b-r-yehoshua» false n) ↔
      3 < n) := by
  refine ⟨by decide, ?_⟩
  simp [cloak,permits,show «rav-huna» ≠ «rav» by decide]

def sizeRule (source speaker : Person) (vessels capacity : Nat) :=
  source = «rav-sheizvi» ∧ speaker = «rav-chisda» ∧ vessels = 1 ∧ capacity ≤ 3
def vesselRule (p : Person) (vessels : Nat) := p = «rava» ∧ vessels = 1

theorem correction (v c : Nat) :
    (participant «rav-nahman-b-yitzhak» = true) ∧
    ((vesselRule «rava» v ∧ ¬ sizeRule «rav-sheizvi» «rav-chisda» v c) ↔
    v = 1 ∧ 3 < c) := by
  refine ⟨by decide, ?_⟩
  simp [vesselRule,sizeRule]; omega

theorem matching (k : Bool) :
    (participant «rav-huna» = true ∧
     participant «rav-nahman-b-yitzhak» = true) ∧
    ((∀ c, cloak «rav-huna-b-r-yehoshua» k c ↔ vesselRule «rava» 1) ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have t := (h 4).mpr ⟨rfl,rfl⟩
    simpa [cloak,permits,show «rav-huna» ≠ «rav» by decide] using t
  · rintro rfl c; simp [cloak,permits,vesselRule]

theorem cannot_reduce_to_capacity :
    (participant «rav-nahman-b-yitzhak» = true) ∧
    (¬ ∃ f : Nat → Prop, ∀ a b, 0 < a → 0 < b →
       (f (a+b) ↔ vesselRule «rava» 1) ∧ (f (a+b) ↔ vesselRule «rava» 2)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨_,h⟩
  have t := h 1 1 (by decide) (by decide)
  simp [vesselRule] at t

theorem split_load (n : Nat) :
    (participant «rav-nahman-b-yitzhak» = true) ∧
    ((∃ a b, 0 < a ∧ 0 < b ∧ a+b = n ∧ a ≤ 3 ∧ b ≤ 3 ∧
     ¬ sizeRule «rav-sheizvi» «rav-chisda» 1 n) ↔ 4 ≤ n ∧ n ≤ 6) := by
  refine ⟨by decide, ?_⟩
  simp only [sizeRule,true_and]
  constructor
  · rintro ⟨_,_,h⟩; omega
  · intro h; exact ⟨3,n-3,by omega⟩
end Talmud.OneVessel
