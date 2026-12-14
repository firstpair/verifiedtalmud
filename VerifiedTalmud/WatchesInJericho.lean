import VerifiedTalmud.Catalog
/-! 27a:4–6. Twelve of the twenty-four were in Jericho. Count priests, Levites and Israelites. The baraita’s alternative list is not modeled. -/
namespace Talmud.WatchesInJericho
open Catalog

def paragraph4 : List String := ["והיאך", "קרבנו", "של", "אדם", "קרב", "והוא", "אינו", "עומד", "על", "גביו", "התקינו", "נביאים", "הראשונים", "עשרים", "וארבעה", "משמרות", "על", "כל", "משמר", "ומשמר", "היה", "מעמד", "בירושלים", "של", "כהני'", "ושל", "לוים", "ושל", "ישראלים", "הגיע", "זמן", "משמר", "לעלות", "כהנים", "ולוים", "עולין", "לירושלים"]
def paragraph5 : List String := ["ת\"ר", "עשרים", "וארבעה", "משמרות", "בארץ", "ישראל", "ושתים", "עשרה", "ביריחו", "שתים", "עשרה", "ביריחו", "נפישן", "להו", "טובא", "אלא", "שתים", "עשרה", "מהן", "ביריחו", "הגיע", "זמן", "המשמר", "לעלות", "חצי", "המשמר", "היה", "עולה", "מארץ", "ישראל", "לירושלים", "וחצי", "המשמר", "היה", "עולה", "מיריחו", "כדי", "שיספקו", "מים", "ומזון", "לאחיהם", "שבירושלים"]
def paragraph6 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "כהנים", "ולוים", "וישראלים", "מעכבין", "את", "הקרבן", "במתניתא", "תנא", "ר\"ש", "בן", "אלעזר", "כהנים", "ולוים", "וכלי", "שיר", "מעכבין", "את", "הקרבן", "במאי", "קמיפלגי", "מר", "סבר", "עיקר", "שירה", "בפה", "ומר", "סבר", "עיקר", "שירה", "בכלי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 80).take 5 = ["רב", "יהודה", "אמר", "שמואל", "כהנים"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 82).take 3 = ["אמר", "שמואל", "כהנים"]) else
  false

theorem textualCase (t j : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 53).take 4 = ["שתים", "עשרה", "מהן", "ביריחו"]) ∧
    (t = 24 → j = 12 → t - j = j) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k l i : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 84).take 6 = ["כהנים", "ולוים", "וישראלים", "מעכבין", "את", "הקרבן"]) ∧
    (k = 1 → l = 1 → i = 1 → k + l + i = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WatchesInJericho
