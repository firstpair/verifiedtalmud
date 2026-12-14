import VerifiedTalmud.Catalog
/-! 19b:20–22. Lengths are in cubits, one for each side of the corner. Rabba cites the teaching in answer to Abaye’s question about a mound. The first flag marks a round stone, which needs two acts of viewing, hewing and dividing. Rabbi Yishmael son of Rabbi Yoḥanan ben Beroka accepts two; Rabbi Shimon ben Elazar speaks only of a square stone. -/
namespace Talmud.StoneAsCornerPiece
open Catalog

def paragraph20 : List String := ["בעא", "מיניה", "אביי", "מרבה", "תל", "המתלקט", "עשרה", "מתוך", "ארבע", "נידון", "משום", "דיומד", "או", "אינו", "נידון", "משום", "דיומד"]
def paragraph21 : List String := ["א\"ל", "תניתוה", "ר'", "שמעון", "בן", "אלעזר", "אומר", "היתה", "שם", "אבן", "מרובעת", "רואין", "כל", "שאילו", "תחלק", "ויש", "בה", "אמה", "לכאן", "ואמה", "לכאן", "נידון", "משום", "דיומד", "ואם", "לאו", "אינו", "נידון", "משום", "דיומד"]
def paragraph22 : List String := ["רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "אומר", "היתה", "שם", "אבן", "עגולה", "רואין", "כל", "שאילו", "תחקק", "ותחלק", "ויש", "בה", "אמה", "לכאן", "ואמה", "לכאן", "נידון", "משום", "דיומד", "ואם", "לאו", "אינו", "נידון", "משום", "דיומד"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev deemed (round twoViewings : Bool) := !round || twoViewings

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 1 = ["מרבה"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 20).take 3 = ["שמעון", "בן", "אלעזר"]) else
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 48).take 7 = ["ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 32).take 9 = ["ויש", "בה", "אמה", "לכאן", "ואמה", "לכאן", "נידון", "משום", "דיומד"]) ∧
    (a ≥ 1 → b ≥ 1 → a + b ≥ 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 56).take 9 = ["היתה", "שם", "אבן", "עגולה", "רואין", "כל", "שאילו", "תחקק", "ותחלק"]) ∧
    (deemed true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.StoneAsCornerPiece
