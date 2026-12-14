import VerifiedTalmud.Catalog
/-! 12b:10–11. No: only four watches returned from the exile, and Jehoiarib was not among them; the list records the four named in the next paragraph. Yehoyariv is named as the watch’s eponym. Each drew its own share and those of its fellows, six in all, so four watches yield twenty-four. -/
namespace Talmud.FourWatchesFromExile
open Catalog

def paragraph10 : List String := ["הכי", "נמי", "מסתברא", "דאי", "לא", "תימא", "הכי", "משמרתו", "של", "יהויריב", "בשניה", "מי", "הואי"]
def paragraph11 : List String := ["והתניא", "ארבע", "משמרות", "עלו", "מן", "הגולה", "ידעיה", "וחרים", "פשחור", "ואימר", "עמדו", "נביאים", "שביניהם", "וחלקום", "לכ\"ד", "משמרות", "בללום", "ונתנום", "בקלפי", "בא", "ידעיה", "ונטל", "חלקו", "וחלק", "חביריו", "שש"]

def words : List String := paragraph10 ++ paragraph11
abbrev returned : List String := ["Jedaiah", "Harim", "Pashhur", "Immer"]
abbrev shares (watches each : Nat) : Nat := watches * each

def inPassage (p : Person) : Bool :=
  if p = «yehoyariv» then decide ((words.drop 9).take 1 = ["יהויריב"]) else
  false

theorem textualCase  :
    (inPassage «yehoyariv» = true ∧
     (words.drop 7).take 6 = ["משמרתו", "של", "יהויריב", "בשניה", "מי", "הואי"]) ∧
    ("Jehoiarib" ∉ returned ∧ returned.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «yehoyariv» = true ∧
     (words.drop 14).take 5 = ["ארבע", "משמרות", "עלו", "מן", "הגולה"]) ∧
    (shares returned.length 6 = 24) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourWatchesFromExile
