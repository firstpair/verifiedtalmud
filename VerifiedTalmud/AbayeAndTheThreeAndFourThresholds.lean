import VerifiedTalmud.Catalog
/-! 16b:1–2. Allow a positive number of measurement units to a handbreadth. The competing three- and four-handbreadth tests differ exactly on a half-open interval one handbreadth wide. Separate the three-handbreadth rule for bridging a gap from the four-handbreadth rule for counting a space as significant. On an integral scale the only width that passes neither test is three. -/
namespace Talmud.AbayeAndTheThreeAndFourThresholds
open Catalog

def paragraph1 : List String := ["אתאן", "לרבן", "שמעון", "בן", "גמליאל", "דאמר", "פחות", "מארבעה", "לבוד", "דאי", "רבנן", "משלשה", "ועד", "ארבעה", "שלשה", "וארבעה", "חד", "הוא"]
def paragraph2 : List String := ["אמר", "אביי", "מדרישא", "רבנן", "סיפא", "נמי", "רבנן", "ומודו", "רבנן", "דכל", "למישרא", "כנגדו", "אי", "איכא", "מקום", "ארבעה", "חשיב", "ואי", "לא", "לא", "חשיב"]

def words : List String := paragraph1 ++ paragraph2
def joins (width limit : Nat) := width < limit

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 19).take 1 = ["אביי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 4 = ["לרבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (u w : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 6).take 3 = ["פחות", "מארבעה", "לבוד"] ∧
     (words.drop 11).take 3 = ["משלשה", "ועד", "ארבעה"]) ∧
    (0 < u → ((joins w (4*u) ∧ ¬ joins w (3*u)) ↔ 3*u ≤ w ∧ w < 4*u)) := by
  refine ⟨by decide, ?_⟩
  unfold joins
  omega

theorem consequence (w : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 18).take 7 = ["אמר", "אביי", "מדרישא", "רבנן", "סיפא", "נמי", "רבנן"] ∧
     (words.drop 30).take 9 = ["אי", "איכא", "מקום", "ארבעה", "חשיב", "ואי", "לא", "לא", "חשיב"]) ∧
    ((¬ joins w 3 ∧ ¬ 4 ≤ w) ↔ w = 3) := by
  refine ⟨by decide, ?_⟩
  unfold joins
  omega

end Talmud.AbayeAndTheThreeAndFourThresholds
