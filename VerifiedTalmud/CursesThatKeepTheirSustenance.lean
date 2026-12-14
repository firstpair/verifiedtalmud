import VerifiedTalmud.Catalog
/-! 75a:4–5. The first flag says God pronounced the curse; the second that a curse was pronounced. A human who provokes another goes after his livelihood; the serpent cursed by God has its food wherever it goes. Rabbi Yosei is taken as Rabbi Yosei ben Ḥalafta. The serpent comes first; then Canaan, who eats what his master eats, the woman whom all pursue, and the ground from which all are fed. -/
namespace Talmud.CursesThatKeepTheirSustenance
open Catalog

def paragraph4 : List String := ["תניא", "אמר", "רבי", "יוסי", "בוא", "וראה", "שלא", "כמדת", "הקב\"ה", "מדת", "בשר", "ודם", "מדת", "בשר", "ודם", "מקניט", "את", "חבירו", "יורד", "עמו", "לחייו", "אבל", "הקב\"ה", "אינו", "כן", "קלל", "את", "הנחש", "עולה", "לגג", "מזונותיו", "עמו", "יורד", "למטה", "מזונותיו", "עמו"]
def paragraph5 : List String := ["קלל", "את", "כנען", "אוכל", "מה", "שרבו", "אוכל", "ושותה", "מה", "שרבו", "שותה", "קלל", "את", "האשה", "הכל", "רצין", "אחריה", "קלל", "את", "האדמה", "הכל", "ניזונין", "הימנה"]

def words : List String := paragraph4 ++ paragraph5
abbrev keepsLivelihood (cursedByGod cursed : Bool) := cursedByGod || !cursed
abbrev cursesListed (first rest : Nat) : Nat := first + rest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 4 = ["אמר", "רבי", "יוסי", "בוא"]) else
  if p = «canaan» then decide ((words.drop 36).take 3 = ["קלל", "את", "כנען"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «canaan» = true ∧
     (words.drop 12).take 9 = ["מדת", "בשר", "ודם", "מקניט", "את", "חבירו", "יורד", "עמו", "לחייו"]) ∧
    (keepsLivelihood false true = false ∧ keepsLivelihood true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f r : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «canaan» = true ∧
     (words.drop 36).take 7 = ["קלל", "את", "כנען", "אוכל", "מה", "שרבו", "אוכל"]) ∧
    (f = 1 → r = 3 → cursesListed f r = 4) := by
  refine ⟨by decide, ?_⟩
  unfold cursesListed
  omega

end Talmud.CursesThatKeepTheirSustenance
