import VerifiedTalmud.Catalog
/-! 120a:11–13. The baraita supporting Rava compares the six days with the seventh: six and one make the seven days of the festival. The flags mark the first night and the verse joining matza with bitter herbs. Then eating matza is an obligation. -/
namespace Talmud.MatzaOptionalExceptTheFirstNight
open Catalog

def paragraph11 : List String := ["תניא", "כוותיה", "דרבא", "(דברים", "טז,", "ח)", "ששת", "ימים", "תאכל", "מצות", "וביום", "השביעי", "עצרת", "לה'", "אלהיך", "מה", "שביעי", "רשות", "אף", "ששת", "ימים", "רשות"]
def paragraph12 : List String := ["מאי", "טעמא", "הוי", "דבר", "שהיה", "בכלל", "ויצא", "מן", "הכלל", "ללמד", "לא", "ללמד", "על", "עצמו", "יצא", "אלא", "ללמד", "על", "הכלל", "כולו", "יצא"]
def paragraph13 : List String := ["יכול", "אף", "לילה", "הראשון", "רשות", "תלמוד", "לומר", "על", "מצות", "ומרורים", "יאכלוהו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev festivalDays (optionalDays seventh : Nat) : Nat := optionalDays + seventh
abbrev obligatoryMatza (firstNight withBitterHerbs : Bool) : Bool := firstNight && withBitterHerbs

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["דרבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 4 = ["ששת", "ימים", "תאכל", "מצות"]) ∧
    (a = 6 → b = 1 → festivalDays a b = 7) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  subst h1
  subst h2
  rfl

theorem consequence (f b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 50).take 4 = ["על", "מצות", "ומרורים", "יאכלוהו"]) ∧
    (obligatoryMatza f b = true ↔ f = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> decide

end Talmud.MatzaOptionalExceptTheFirstNight
