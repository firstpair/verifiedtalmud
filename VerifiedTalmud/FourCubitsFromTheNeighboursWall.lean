import VerifiedTalmud.Catalog
/-! 22a:13–14. The first number is the four cubits the mishna requires, the second any further distance; at least four. The first flag marks a new wall, the second a site near the neighbour’s wall. The distance is demanded of the one who builds next to an existing wall. -/
namespace Talmud.FourCubitsFromTheNeighboursWall
open Catalog

def paragraph13 : List String := ["מתני׳", "מי", "שהיה", "כותלו", "סמוך", "לכותל", "חבירו", "לא", "יסמוך", "לו", "כותל", "אחר", "אא\"כ", "הרחיק", "ממנו", "ארבע", "אמות", "החלונות", "בין", "מלמעלן", "בין", "מלמטן", "בין", "כנגדן", "ארבע", "אמות:"]
def paragraph14 : List String := ["גמ׳", "וקמא", "היכי", "סמיך", "אמר", "רב", "יהודה", "הכי", "קאמר"]

def words : List String := paragraph13 ++ paragraph14
abbrev wallGap (required extra : Nat) : Nat := required + extra
abbrev mustDistance (newWall nearNeighbour : Bool) : Bool := newWall && nearNeighbour

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 31).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (e : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 15).take 11 = ["ארבע", "אמות", "החלונות", "בין", "מלמעלן", "בין", "מלמטן", "בין", "כנגדן", "ארבע", "אמות:"]) ∧
    (wallGap 4 0 = 4 ∧ wallGap 4 e = 4 + e) := by
  refine ⟨by decide, ?_⟩
  unfold wallGap
  omega

theorem consequence (n : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 27).take 3 = ["וקמא", "היכי", "סמיך"]) ∧
    (mustDistance true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.FourCubitsFromTheNeighboursWall
