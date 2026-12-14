import VerifiedTalmud.Catalog
/-! 72a:3–4. If killing him would incur bloodguilt he is liable for the barrel; if not, he is exempt. The flags mark bloodguilt and the breaking. A man does not restrain himself over his money, so the burglar assumes the owner will resist and would kill him; the Torah says to kill first one who comes to kill. The flags mark the resistance and the burglar’s readiness to kill. -/
namespace Talmud.BurglarAndTheBrokenBarrel
open Catalog

def paragraph3 : List String := ["מתני׳", "הבא", "במחתרת", "נידון", "על", "שם", "סופו", "היה", "בא", "במחתרת", "ושבר", "את", "החבית", "אם", "יש", "לו", "דמים", "חייב", "אם", "אין", "לו", "דמים", "פטור:"]
def paragraph4 : List String := ["גמ׳", "אמר", "רבא", "מאי", "טעמא", "דמחתרת", "חזקה", "אין", "אדם", "מעמיד", "עצמו", "על", "ממונו", "והאי", "מימר", "אמר", "אי", "אזילנא", "קאי", "לאפאי", "ולא", "שביק", "לי", "ואי", "קאי", "לאפאי", "קטילנא", "ליה", "והתורה", "אמרה", "אם", "בא", "להורגך", "השכם", "להורגו"]

def words : List String := paragraph3 ++ paragraph4
abbrev liableForBarrel (bloodguilt broke : Bool) : Bool := bloodguilt && broke
abbrev mayKillFirst (ownerResists burglarWouldKill : Bool) : Bool := ownerResists && burglarWouldKill

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 24).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 5 = ["אם", "יש", "לו", "דמים", "חייב"]) ∧
    (liableForBarrel b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 53).take 5 = ["אם", "בא", "להורגך", "השכם", "להורגו"]) ∧
    (mayKillFirst r k = true ↔ r = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases k <;> decide

end Talmud.BurglarAndTheBrokenBarrel
