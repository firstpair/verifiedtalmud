import VerifiedTalmud.Catalog
/-! 106b:1–3. The first flag marks an enclosure, the second an animal that still needs trapping there. Rabban Shimon ben Gamliel, written רשב״ג, is not linked. Never fish; a wild animal under the Rabbis but not under Rabbi Yehuda, which reconciles the two sources. -/
namespace Talmud.DeerAndFishponds
open Catalog

def paragraph1 : List String := ["וצבי", "לגינה", "ולחצר", "ולביברין", "[חייב]", "רשב\"ג", "אומר", "לא", "כל", "הביברין", "שוין", "זה", "הכלל", "מחוסר", "צידה", "פטור", "שאינו", "מחוסר", "צידה", "חייב:"]
def paragraph2 : List String := ["גמ׳", "תנן", "התם", "אין", "צדין", "דגים", "מן", "הביברין", "בי\"ט", "ואין", "נותנין", "לפניהם", "מזונות", "אבל", "צדין", "חיה", "ועוף", "ונותנין", "לפניהם", "מזונות", "ורמינהו", "ביברין", "של", "חיות", "ושל", "עופות", "ושל", "דגים", "אין", "צדין", "מהם", "ביום", "טוב", "ואין", "נותנין", "לפניהם", "מזונות", "קשיא", "חיה", "אחיה", "קשיא", "עופות", "אעופות"]
def paragraph3 : List String := ["בשלמא", "חיה", "אחיה", "לא", "קשיא", "הא", "רבי", "יהודה", "הא", "רבנן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev liableForTrapping (enclosed stillNeedsTrapping : Bool) := enclosed && !stillNeedsTrapping
abbrev mayTakeOnYomTov (fish yehudaView : Bool) := !fish && !yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 68).take 3 = ["הא", "רבי", "יהודה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 5 = ["זה", "הכלל", "מחוסר", "צידה", "פטור"]) ∧
    (liableForTrapping e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 5 = ["אין", "צדין", "דגים", "מן", "הביברין"]) ∧
    (mayTakeOnYomTov true false = false ∧ mayTakeOnYomTov false false = true ∧ mayTakeOnYomTov false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeerAndFishponds
