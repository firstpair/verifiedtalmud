import VerifiedTalmud.Catalog
/-! 52b:2–3. As with consecrated property, the purchaser keeps the more favourable price; the prices are illustrative numbers. The first flag records that they need cash; the second that someone is available to give it. Sometimes they need money and no one gives it until produce is sold. -/
namespace Talmud.OrphansProduceAtTheOldPrice
open Catalog

def paragraph2 : List String := ["יהבי", "להו", "זוזי", "ליתמי", "אפירי", "אייקר", "לא", "יהא", "כח", "הדיוט", "חמור", "מהקדש", "זול", "סבור", "מינה", "היינו", "דרב", "חנילאי", "בר", "אידי"]
def paragraph3 : List String := ["אמר", "להו", "רב", "שישא", "בריה", "דרב", "אידי", "הא", "רעה", "הוא", "לדידהו", "דזמנין", "דמצטרכי", "לזוזי", "וליכא", "דיהיב", "להו", "עד", "דיהבי", "להו", "פירי"]

def words : List String := paragraph2 ++ paragraph3
abbrev orphansPrice (old new : Nat) : Nat := min old new
abbrev arrangementGood (needCash cashAvailable : Bool) := !needCash || cashAvailable

def inPassage (p : Person) : Bool :=
  if p = «rav-hanilai-b-idi» then decide ((words.drop 16).take 4 = ["דרב", "חנילאי", "בר", "אידי"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 22).take 5 = ["רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (o n : Nat) :
    (inPassage «rav-hanilai-b-idi» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 5).take 7 = ["אייקר", "לא", "יהא", "כח", "הדיוט", "חמור", "מהקדש"]) ∧
    (o = 6 → n = 8 → orphansPrice o n = 6) := by
  refine ⟨by decide, ?_⟩
  unfold orphansPrice
  omega

theorem consequence (c : Bool) :
    (inPassage «rav-hanilai-b-idi» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 31).take 6 = ["דזמנין", "דמצטרכי", "לזוזי", "וליכא", "דיהיב", "להו"]) ∧
    (arrangementGood true false = false ∧ arrangementGood false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.OrphansProduceAtTheOldPrice
