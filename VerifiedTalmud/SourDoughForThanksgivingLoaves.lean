import VerifiedTalmud.Catalog
/-! 23b:3–5. Code proper matza as one and leaven as two. Dough soured to Rabbi Meir’s mark is, for Rabbi Yehuda, proper matza; Rabbi Zeira asks about one who vowed matza or leaven loaves and brought such dough. The same coding: dough soured to Rabbi Yehuda’s mark is leaven for Rabbi Meir, abbreviated ר״מ and not modeled. -/
namespace Talmud.SourDoughForThanksgivingLoaves
open Catalog

def paragraph3 : List String := ["בעי", "רבי", "זירא", "האומר", "הרי", "עלי", "לחמי", "תודה", "מן", "החמץ", "או", "מן", "המצה", "והביא", "שיאור", "מהו"]
def paragraph4 : List String := ["שיאור", "דמאן", "אי", "שיאור", "דר\"מ", "לרבי", "יהודה", "מצה", "מעלייתא", "היא"]
def paragraph5 : List String := ["אי", "דרבי", "יהודה", "לר\"מ", "חמץ", "הוא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev status (meirsSeor yehudaJudges : Bool) : Nat := if meirsSeor && yehudaJudges then 1 else if !meirsSeor && !yehudaJudges then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["בעי", "רבי", "זירא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 3 = ["לרבי", "יהודה", "מצה"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 5 = ["לרבי", "יהודה", "מצה", "מעלייתא", "היא"]) ∧
    (status true true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 2 = ["חמץ", "הוא"]) ∧
    (status false false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SourDoughForThanksgivingLoaves
