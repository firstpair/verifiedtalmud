import VerifiedTalmud.Catalog
/-! 20b:7–8. If the wine was removed during the visit and the house fell after the visitor left, neither the visit nor the interval spent clearing the house contains the collapse. Hold the collapse time fixed. In a half-open occupancy interval, a delay would place the visitor inside at collapse exactly when it exceeds the time between departure and collapse. No cause of the collapse is assumed. -/
namespace Talmud.HunaAndTheUnstableHouse
open Catalog

def paragraph7 : List String := ["רב", "הונא", "הוה", "ליה", "ההוא", "חמרא", "בההוא", "ביתא", "רעיעא", "ובעי", "לפנוייה", "עייליה", "לרב", "אדא", "בר", "אהבה", "להתם", "משכי'", "בשמעתא", "עד", "דפנייה", "בתר", "דנפק", "נפל", "ביתא", "ארגיש", "רב", "אדא", "בר", "אהבה", "איקפד"]
def paragraph8 : List String := ["סבר", "לה", "כי", "הא", "דאמר", "רבי", "ינאי", "לעולם", "אל", "יעמוד", "אדם", "במקום", "סכנה", "ויאמר", "עושין", "לי", "נס", "שמא", "אין", "עושין", "לו", "נס", "ואם", "תימצי", "לומר", "עושין", "לו", "נס", "מנכין", "לו", "מזכיותיו", "אמר", "רב", "חנן", "מאי", "קרא", "דכתיב", "(בראשית", "לב,", "יא)", "קטנתי", "מכל", "החסדים", "ומכל", "האמת"]

def words : List String := paragraph7 ++ paragraph8
def exposed (entry exit fall : Nat) := entry ≤ fall ∧ fall < exit

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 2 = ["רב", "הונא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 36).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 19).take 6 = ["עד", "דפנייה", "בתר", "דנפק", "נפל", "ביתא"]) ∧
    (a ≤ b → b ≤ c → c < d → b < d ∧ ¬ exposed a c d ∧ ¬ exposed a b d) := by
  refine ⟨by decide, ?_⟩
  unfold exposed
  omega

theorem consequence (a b c d : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 21).take 4 = ["בתר", "דנפק", "נפל", "ביתא"] ∧
     (words.drop 38).take 6 = ["לעולם", "אל", "יעמוד", "אדם", "במקום", "סכנה"]) ∧
    (a ≤ b → b < c → (exposed a (b+d) c ↔ c-b < d)) := by
  refine ⟨by decide, ?_⟩
  unfold exposed
  omega

end Talmud.HunaAndTheUnstableHouse
