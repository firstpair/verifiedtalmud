import VerifiedTalmud.Catalog
/-! 54b:8–10. Ravina is taken as the elder of that name because he puts the question to Rava. The flag records that the verse is still needed for its own context. -/
namespace Talmud.RavinaAsksRava
open Catalog

def paragraph8 : List String := ["אלא", "העראה", "דכתיבא", "גבי", "אחות", "אב", "ואחות", "אם", "למה", "לי"]
def paragraph9 : List String := ["לכדבעא", "מיניה", "רבינא", "מרבא", "המערה", "בזכור", "מהו", "בזכור", "משכבי", "אשה", "כתיבא"]
def paragraph10 : List String := ["אלא", "המערה", "בבהמה", "מהו", "אמר", "ליה", "אם", "אינו", "ענין", "להעראה", "דכתיבא", "גבי", "אחות", "אב", "ואחות", "אם", "דאתיא", "בהקישא", "מדרבי", "יונה", "תנהו", "ענין", "להעראה", "דבהמה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev asked (p : Person) : Option Person := if p = «ravina-(i)» then some «rava» else none
abbrev applyElsewhere (neededHere : Bool) := !neededHere

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 12).take 2 = ["רבינא", "מרבא"]) else
  if p = «rava» then decide ((words.drop 13).take 1 = ["מרבא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 4 = ["לכדבעא", "מיניה", "רבינא", "מרבא"]) ∧
    (asked «ravina-(i)» = some «rava») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 10 = ["אם", "אינו", "ענין", "להעראה", "דכתיבא", "גבי", "אחות", "אב", "ואחות", "אם"]) ∧
    (applyElsewhere n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.RavinaAsksRava
