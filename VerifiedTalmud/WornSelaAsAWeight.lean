import VerifiedTalmud.Catalog
/-! 52a:15–16. A sela is four dinars; the limit is two. The first flag says the coin has fallen below the limit. The second selects Rav Huna’s reading, on which it is cut up either way; Rabbi Ami lets it be kept. -/
namespace Talmud.WornSelaAsAWeight
open Catalog

def paragraph15 : List String := ["תנן", "התם", "סלע", "שנפסלה", "והתקינה", "שיהא", "שוקל", "בה", "משקלות", "טמאה", "עד", "כמה", "תיפחת", "ויהא", "רשאי", "לקיימה", "לסלע", "שני", "דינרים", "פחות", "מכן", "יקוץ"]
def paragraph16 : List String := ["יתר", "על", "כן", "מאי", "אמר", "רב", "הונא", "פחות", "מכן", "יקוץ", "יתר", "על", "כן", "יקוץ", "רבי", "אמי", "אמר", "פחות", "מכן", "יקוץ", "יתר", "על", "כן", "יקיים"]

def words : List String := paragraph15 ++ paragraph16
abbrev mustCutUp (belowLimit likeHuna : Bool) := belowLimit || likeHuna

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 26).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 36).take 3 = ["רבי", "אמי", "אמר"]) else
  false

theorem textualCase (s l : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 16).take 6 = ["לסלע", "שני", "דינרים", "פחות", "מכן", "יקוץ"]) ∧
    (s = 4 → l = 2 → l + l = s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 39).take 7 = ["פחות", "מכן", "יקוץ", "יתר", "על", "כן", "יקיים"]) ∧
    (mustCutUp false h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WornSelaAsAWeight
