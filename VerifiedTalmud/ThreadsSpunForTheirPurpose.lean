import VerifiedTalmud.Catalog
/-! 9a:9–10. A true flag marks threads taken from balls of yarn, as opposed to protruding or loose ends. The second flag records that they were spun for the sake of the commandment. -/
namespace Talmud.ThreadsSpunForTheirPurpose
open Catalog

def paragraph9 : List String := ["ובית", "הלל", "לית", "להו", "דרב", "יהודה", "אמר", "רב", "דאמר", "רב", "יהודה", "אמר", "רב", "עשאה", "מן", "הקוצין", "ומן", "הנימין", "ומן", "הגרדין", "פסולה", "מן", "הסיסין", "כשרה"]
def paragraph10 : List String := ["כי", "אמריתה", "קמיה", "דשמואל", "אמר", "לי", "אף", "מן", "הסיסין", "נמי", "פסולה", "(אלמא)", "דבעינן", "טויה", "לשמה", "ה\"נ", "נבעיא", "סוכה", "עשויה", "לשמה"]

def words : List String := paragraph9 ++ paragraph10
abbrev validRav (fromBalls : Bool) := fromBalls
abbrev validShmuel (fromBalls spunForIt : Bool) := spunForIt

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 9).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 11).take 3 = ["אמר", "רב", "עשאה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 27).take 1 = ["דשמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 21).take 3 = ["מן", "הסיסין", "כשרה"]) ∧
    (validRav s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 30).take 5 = ["אף", "מן", "הסיסין", "נמי", "פסולה"]) ∧
    (validShmuel true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ThreadsSpunForTheirPurpose
