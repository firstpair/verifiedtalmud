import VerifiedTalmud.Catalog
/-! 19a:19–21. The definition decides whether the upper pool, with or without the lower one joined to it, holds the forty se’a of a ritual bath. Ulla asks whether Rabbi Yehuda joins water in this way; a pool of forty se’a needs no joining. Upper and lower pools of twenty se’a each, with forty in the middle and a rain stream passing between them. Rabbi Yehuda reports that Rabbi Meir allowed immersion in the upper one, so the stream joins twenty and twenty. -/
namespace Talmud.PoolsJoinedByARainStream
open Catalog

def paragraph19 : List String := ["אמר", "עולא", "בעי", "מיניה", "מרבי", "יוחנן", "לרבי", "יהודה", "מהו", "להטביל", "מחטין", "וצינוריות", "בראשו", "של", "ראשון"]
def paragraph20 : List String := ["גוד", "אחית", "אית", "ליה", "לרבי", "יהודה", "גוד", "אסיק", "לית", "ליה", "או", "דלמא", "גוד", "אסיק", "נמי", "אית", "ליה"]
def paragraph21 : List String := ["א\"ל", "תניתוה", "שלש", "גממיות", "בנחל", "העליונה", "התחתונה", "והאמצעית", "העליונה", "והתחתונה", "של", "עשרים", "עשרים", "סאה", "והאמצעית", "של", "ארבעים", "סאה", "וחרדלית", "של", "גשמים", "עוברת", "ביניהן", "רבי", "יהודה", "אומר", "מאיר", "היה", "אומר", "מטביל", "בעליונה"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev validMikveh (upper lower : Nat) (joined : Bool) : Bool := if joined then upper + lower ≥ 40 else upper ≥ 40

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 3 = ["אמר", "עולא", "בעי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["מרבי", "יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 3 = ["לרבי", "יהודה", "מהו"]) else
  if p = «rabbi-meir» then decide ((words.drop 58).take 3 = ["מאיר", "היה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 7 = ["מהו", "להטביל", "מחטין", "וצינוריות", "בראשו", "של", "ראשון"]) ∧
    (validMikveh 40 0 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 40).take 6 = ["העליונה", "והתחתונה", "של", "עשרים", "עשרים", "סאה"]) ∧
    (validMikveh 20 20 true = true ∧ validMikveh 20 20 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PoolsJoinedByARainStream
