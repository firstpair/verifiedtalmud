import VerifiedTalmud.Catalog
/-! 19b:23. Count division of a square as one step and squaring a round stone before division as two. Rabbi Shimon ben Elazar admits one, Rabbi Yishmael son of Rabbi Yoḥanan ben Beroka even two. Require one cubit on each arm. Within a budget of two operations the round case is subject to the same dimensions as the square case with one. -/
namespace Talmud.ImaginingTheCornerStone
open Catalog

def words : List String := ["במאי", "קא", "מיפלגי", "מר", "סבר", "חד", "רואין", "אמרינן", "תרי", "רואין", "לא", "אמרינן", "ומר", "סבר", "אפי'", "תרי", "רואין", "נמי", "אמרינן"]

def context19bp21 : List String := ["א\"ל", "תניתוה", "ר'", "שמעון", "בן", "אלעזר", "אומר", "היתה", "שם", "אבן", "מרובעת", "רואין", "כל", "שאילו", "תחלק", "ויש", "בה", "אמה", "לכאן", "ואמה", "לכאן", "נידון", "משום", "דיומד", "ואם", "לאו", "אינו", "נידון", "משום", "דיומד"]
def context19bp22 : List String := ["רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "אומר", "היתה", "שם", "אבן", "עגולה", "רואין", "כל", "שאילו", "תחקק", "ותחלק", "ויש", "בה", "אמה", "לכאן", "ואמה", "לכאן", "נידון", "משום", "דיומד", "ואם", "לאו", "אינו", "נידון", "משום", "דיומד"]
def fits (budget steps a b : Nat) := steps ≤ budget ∧ 1 ≤ a ∧ 1 ≤ b
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((context19bp21.drop 2).take 4 = ["ר'", "שמעון", "בן", "אלעזר"]) else
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((context19bp22.drop 0).take 8 = ["רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה"]) else
  false

theorem textualCase (n a b : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 5).take 7 = ["חד", "רואין", "אמרינן", "תרי", "רואין", "לא", "אמרינן"]) ∧
    (((context19bp22.drop 16).take 8 = ["תחקק", "ותחלק", "ויש", "בה", "אמה", "לכאן", "ואמה", "לכאן"]) ∧ ((fits 2 n a b ∧ ¬ fits 1 n a b) ↔ n = 2 ∧ 1 ≤ a ∧ 1 ≤ b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold fits
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 14).take 5 = ["אפי'", "תרי", "רואין", "נמי", "אמרינן"]) ∧
    (((context19bp22.drop 16).take 8 = ["תחקק", "ותחלק", "ויש", "בה", "אמה", "לכאן", "ואמה", "לכאן"]) ∧ ((fits 2 2 a b ↔ fits 1 1 a b) ∧ (a = 0 → ¬ fits 2 2 a b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold fits
  omega

end Talmud.ImaginingTheCornerStone
