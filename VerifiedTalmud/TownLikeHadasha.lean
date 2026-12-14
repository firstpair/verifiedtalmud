import VerifiedTalmud.Catalog
/-! 60a:13–15. Rabbi Yehuda reports fifty residents, men, women and children together. Rav Huna and Rav Yehuda disagree, and the passage does not say who holds which view. The first flag is the view that a remainder is required. -/
namespace Talmud.TownLikeHadasha
open Catalog

def paragraph13 : List String := ["אלא", "א\"כ", "עשה", "חוצה", "לה", "כעיר", "חדשה:", "תניא", "א\"ר", "יהודה", "עיר", "אחת", "היתה", "ביהודה", "וחדשה", "שמה", "והיו", "בה", "נ'", "דיורים", "אנשים", "ונשים", "וטף", "ובה", "היו", "משערים", "חכמים", "והיא", "היתה", "שיור"]
def paragraph14 : List String := ["איבעיא", "להו", "חדשה", "מהו", "חדשה", "כי", "היכי", "דאיהי", "הויא", "שיור", "לגדולה", "גדולה", "נמי", "הויא", "שיור", "לקטנה"]
def paragraph15 : List String := ["אלא", "כעין", "חדשה", "מהו", "רב", "הונא", "ורב", "יהודה", "חד", "אמר", "בעיא", "שיור", "וחד", "אמר", "לא", "בעיא", "שיור:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev eruvValid (needsRemainder hasRemainder : Bool) := !needsRemainder || hasRemainder

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 3 = ["יהודה", "עיר", "אחת"]) else
  if p = «rav-huna» then decide ((words.drop 50).take 2 = ["רב", "הונא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 52).take 2 = ["ורב", "יהודה"]) else
  false

theorem textualCase (m w c : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 10).take 6 = ["עיר", "אחת", "היתה", "ביהודה", "וחדשה", "שמה"]) ∧
    (m + w + c = 50 → m + w ≤ 50) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 54).take 8 = ["חד", "אמר", "בעיא", "שיור", "וחד", "אמר", "לא", "בעיא"]) ∧
    (eruvValid n false = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TownLikeHadasha
