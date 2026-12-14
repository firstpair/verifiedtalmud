import VerifiedTalmud.Catalog
/-! 122a:1–2. For three pilgrim festivals, when the Sages gathered, until she was sent to Rav Yosef. The Rav Adda bar Ahava who sent her is left unnamed: the catalog has two. From the baraita of the gentile who called his fruit orla: his words count for nothing, as he meant only to praise his wares; the flags mark a gentile and a motive to praise. -/
namespace Talmud.GentileSellerPraisesWares
open Catalog

def paragraph1 : List String := ["תלתא", "ריגלי", "אמר", "לה", "רב", "אדא", "בר", "אהבה", "זיל", "לקמיה", "דרב", "יוסף", "דחריף", "סכינא"]
def paragraph2 : List String := ["אזלה", "קמיה", "פשט", "מהא", "מתניתין", "עובד", "כוכבים", "שהיה", "מוכר", "פירות", "בשוק", "ואמר", "פירות", "הללו", "של", "ערלה", "הן", "של", "עזיקה", "הן", "של", "נטע", "רבעי", "הן", "לא", "אמר", "כלום", "לא", "נתכוון", "אלא", "להשביח", "מקחו"]

def words : List String := paragraph1 ++ paragraph2
abbrev festivals : List String := ["Pesach", "Shavuot", "Sukkot"]
abbrev believed (gentile enhancingWares : Bool) : Bool := !(gentile && enhancingWares)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 10).take 2 = ["דרב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 2 = ["תלתא", "ריגלי"]) ∧
    (festivals.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 38).take 8 = ["לא", "אמר", "כלום", "לא", "נתכוון", "אלא", "להשביח", "מקחו"]) ∧
    (believed true true = false ∧ believed false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.GentileSellerPraisesWares
