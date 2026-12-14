import VerifiedTalmud.Catalog
/-! 70a:15. Let h be the time to walk half a mil and m a full mil in the same unit. The same units apply. Reaching half a mil is equivalent here to twice the wait covering a mil. -/
namespace Talmud.HalfMilDelay
open Catalog

def words : List String := ["אמר", "רבה", "בר", "רב", "הונא", "בא", "מן", "הדרך", "ושימש", "מטתו", "הוויין", "לו", "בנים", "ויתקין", "תנו", "רבנן", "הבא", "מבית", "הכסא", "אל", "ישמש", "מטתו", "עד", "שישהה", "שיעור", "חצי", "מיל", "מפני", "ששד", "בית", "הכסא", "מלוה", "עמו", "ואם", "שימש", "הוויין", "לו", "בנים", "נכפים"]

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 1).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (h m w : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 16).take 6 = ["הבא", "מבית", "הכסא", "אל", "ישמש", "מטתו"]) ∧
    (h + h = m → w < h → 2*w < m) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h m w : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 22).take 5 = ["עד", "שישהה", "שיעור", "חצי", "מיל"]) ∧
    (h + h = m → h ≤ w → m ≤ 2*w) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HalfMilDelay
