import VerifiedTalmud.Catalog
/-! 23b:1–5. Match the three grounds of susceptibility to the lower receptacle, middle sieve, and upper metal part. Each identifies a different component. Record susceptibility through support, handling as a utensil, and permission to drag. Hold the first two facts fixed. On bare soil Rabbi Yehuda’s compression rationale changes only the last answer in the stated contrast. -/
namespace Talmud.PepperMillAndChildsWagon
open Catalog

def paragraph1 : List String := ["מתני׳", "הרחים", "של", "פלפלין", "טמאה", "משום", "שלשה", "כלים", "משום", "כלי", "קבול", "ומשום", "כלי", "מתכת", "ומשום", "כלי", "כברה:"]
def paragraph2 : List String := ["גמ׳", "תנא", "תחתונה", "משום", "כלי", "קבול", "אמצעית", "משום", "כלי", "כברה", "עליונה", "משום", "כלי", "מתכת:"]
def paragraph3 : List String := ["מתני׳", "עגלה", "של", "קטן", "טמאה", "מדרס", "ונטלת", "בשבת", "ואינה", "נגררת", "אלא", "על", "גבי", "כלים"]
def paragraph4 : List String := ["ר'", "יהודה", "אומר", "כל", "הכלים", "אין", "נגררין", "חוץ", "מן", "העגלה", "מפני", "שהיא", "כובשת:"]
def paragraph5 : List String := ["גמ׳", "עגלה", "של", "קטן", "טמאה", "מדרס", "דהא", "סמיך", "עלויה", "ונטלת", "בשבת", "משום", "דאיכא", "תורת", "כלי", "עלה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
def context23bp4 : List String := ["ר'", "יהודה", "אומר", "כל", "הכלים", "אין", "נגררין", "חוץ", "מן", "העגלה", "מפני", "שהיא", "כובשת:"]
inductive Section where
  | bottom | middle | top
  deriving DecidableEq
inductive Basis where
  | receptacle | sieve | metal
  deriving DecidableEq
def basis : Section → Basis
  | .bottom => .receptacle
  | .middle => .sieve
  | .top => .metal
def wagon (supported utensil covered compresses : Bool) :=
  (supported, utensil, covered || compresses)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context23bp4.drop 0).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (a b : Section) :
    ((words.drop 1).take 3 = ["הרחים", "של", "פלפלין"] ∧
     (words.drop 19).take 4 = ["תחתונה", "משום", "כלי", "קבול"] ∧
     (words.drop 23).take 4 = ["אמצעית", "משום", "כלי", "כברה"]) ∧
    (basis a = basis b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 3 = ["עגלה", "של", "קטן"] ∧
     (words.drop 55).take 3 = ["מפני", "שהיא", "כובשת:"] ∧
     (words.drop 64).take 3 = ["דהא", "סמיך", "עלויה"] ∧
     (words.drop 71).take 3 = ["תורת", "כלי", "עלה"]) ∧
    (wagon true true false c = (true, true, c) ∧ wagon true true true c = (true, true, true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PepperMillAndChildsWagon
