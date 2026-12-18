import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Shevuot 30a:11–12 and 30b:2–8. Distinguish a court's
directions from conduct after both parties are offered seats.
No conclusion here authorizes the attendant's conduct. -/
namespace Talmud.SeatingParity
open Catalog

def seating (p : Option Person) (a b : Prop) :=
  (a ↔ b) ∧ (a → p = some «rabbi-yehudah-b-ilai»)
def judgment (via : Person) (final judge a b : Prop) :=
  via = «rav-huna» ∧ seating (some «rabbi-yehudah-b-ilai») a b ∧ (final → judge ∧ ¬ a ∧ ¬ b)

def attribution11 : List String := ["ת\"ר", "ועמדו", "שני", "האנשים", "מצוה", "לבעלי", "דינין", "שיעמדו", "אמר", "ר'", "יהודה", "שמעתי", "שאם", "רצו", "להושיב", "את", "שניהם", "מושיבין", "איזהו", "אסור", "שלא", "יהא", "אחד", "עומד", "ואחד", "יושב", "אחד", "מדבר", "כל", "צרכו", "ואחד", "אומר", "לו", "קצר", "דבריך"]
def attribution2 : List String := ["אמר", "עולא", "מחלוקת", "בבעלי", "דינין", "אבל", "בעדים", "דברי", "הכל", "בעמידה", "דכתיב", "(דברים", "יט,", "יז)", "ועמדו", "שני", "האנשים", "אמר", "רב", "הונא", "מחלוקת", "בשעת", "משא", "ומתן", "אבל", "בשעת", "גמר", "דין", "דברי", "הכל", "דיינין", "בישיבה", "ובעלי", "דינין", "בעמידה", "דכתיב", "(שמות", "יח,", "יג)", "וישב", "משה", "לשפוט", "את", "העם", "ויעמוד", "העם"]
def attribution6 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "האי", "צורבא", "מרבנן", "ועם", "הארץ", "דאית", "להו", "דינא", "בהדי", "הדדי", "מותבינן", "ליה", "לצורבא", "מרבנן", "ולעם", "הארץ", "נמי", "אמרינן", "ליה", "תיב", "ואי", "קאי", "לית", "לן", "בה"]

def participant (p : Person) : Bool :=
  if p = «ulla» then decide ((attribution2.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «moses» then decide ((attribution2.drop 39).take 3 = ["וישב", "משה", "לשפוט"]) else
  if p = «rabbah-b-rav-huna» then decide ((attribution6.drop 0).take 5 = ["אמר", "רבה", "בר", "רב", "הונא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution11.drop 8).take 3 = ["אמר", "ר'", "יהודה"]) else
  false

theorem room (a b : Prop) :
    (seating (some «rabbi-yehudah-b-ilai») a b ∧ ¬ seating none a b) ↔ a ∧ b := by
  simp [seating]; grind

theorem symmetric (a b : Prop) :
    seating (some «rabbi-yehudah-b-ilai») a b ↔ seating (some «rabbi-yehudah-b-ilai») b a := by
  simp [seating,iff_comm]

theorem final (j a b : Prop) : (participant «ulla» = true ∧
     participant «moses» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (judgment «rav-huna» True j a b ↔ j ∧ ¬ a ∧ ¬ b) := by
  refine ⟨by decide, ?_⟩
  simp [judgment,seating]; grind

theorem lost_option (j a b : Prop) :
    (participant «ulla» = true ∧
     participant «moses» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    ((judgment «rav-huna» False j a b ∧ ¬ judgment «rav-huna» True j a b) ↔
      (a ↔ b) ∧ (¬ j ∨ a)) := by
  refine ⟨by decide, ?_⟩
  rw [(final j a b).2]; simp [judgment,seating]; grind

def invitation (p : Person) (scholarOffered otherOffered : Prop) :=
  p = «rabbah-b-rav-huna» ∧ scholarOffered ∧ otherOffered

theorem choice (stays : Prop) :
    (invitation «rabbah-b-rav-huna» True True ∧ ¬ seating (some «rabbi-yehudah-b-ilai») True stays) ↔ ¬ stays := by
  simp [invitation,seating]

inductive Cause | accepts | declines | attendant deriving DecidableEq
def trial (judge litigant : Person) (c : Cause) :=
  judge = «rav-pappa» ∧ litigant = «rav-bar-sherevya» ∧ c = .attendant
def visible (c : Cause) := c = .accepts

theorem appearance (c : Cause) (h : trial «rav-pappa» «rav-bar-sherevya» c) :
    ¬ visible c ∧ (visible c ↔ visible .declines) ∧ c ≠ .declines := by
  simp [trial] at h; simp [visible,h]

theorem cannot_recover :
    (participant «rabbah-b-rav-huna» = true) ∧
    (¬ ∃ f : Prop → Prop, ∀ c, f (visible c) ↔ trial «rav-pappa» «rav-bar-sherevya» c) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩
  have a := h .attendant
  have b := h .declines
  simp [visible,trial] at a b; contradiction

def suspect (p : Person) (early fixedStudy : Prop) :=
  p = «rabbah-b-rav-huna» ∧ early ∧ ¬ fixedStudy

theorem regular (early : Prop) :
    (suspect «rabbah-b-rav-huna» early False ∧ ¬ suspect «rabbah-b-rav-huna» early True) ↔ early := by
  simp [suspect]

end Talmud.SeatingParity
