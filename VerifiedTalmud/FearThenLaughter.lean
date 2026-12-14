import VerifiedTalmud.Catalog
/-! 106b:8–9. Let f and l be the times of fear and of laughter on one scale, with a single change between them at time c. The verse quoted in reply names swallowing and then disgorging. Count the two stages in order. -/
namespace Talmud.FearThenLaughter
open Catalog

def paragraph8 : List String := ["ואמר", "רבי", "יצחק", "מאי", "דכתיב", "(תהלים", "נב,", "ח)", "ויראו", "צדיקים", "וייראו", "ועליו", "ישחקו", "בתחילה", "ייראו", "ולבסוף", "ישחקו"]
def paragraph9 : List String := ["וא\"ר", "יצחק", "מאי", "דכתיב", "(איוב", "כ,", "טו)", "חיל", "בלע", "ויקיאנו", "מבטנו", "יורישנו", "אל", "אמר", "דוד", "לפני", "הקב\"ה", "רבש\"ע", "ימות", "דואג", "אמר", "לו", "חיל", "בלע", "ויקיאנו", "אמר", "לפניו", "מבטנו", "יורישנו", "אל"]

def words : List String := paragraph8 ++ paragraph9


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 3 = ["ואמר", "רבי", "יצחק"]) else
  if p = «king-david» then decide ((words.drop 31).take 1 = ["דוד"]) else
  if p = «doeg» then decide ((words.drop 36).take 1 = ["דואג"]) else
  false

theorem textualCase (f c l : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «king-david» = true ∧
     inPassage «doeg» = true ∧
     (words.drop 13).take 4 = ["בתחילה", "ייראו", "ולבסוף", "ישחקו"]) ∧
    (f < c → c ≤ l → f < l) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s d : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «king-david» = true ∧
     inPassage «doeg» = true ∧
     (words.drop 35).take 2 = ["ימות", "דואג"] ∧
     (words.drop 24).take 3 = ["חיל", "בלע", "ויקיאנו"]) ∧
    (s = 1 → d = s + 1 → d = 2 ∧ s < d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FearThenLaughter
