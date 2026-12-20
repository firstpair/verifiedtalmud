import VerifiedTalmud.Catalog
/-! 34a:4, 34a:6–7, 34a:8–9, 34a:12. Use the stated order of libations, additional offerings and frankincense vessels. This order cannot simultaneously place the vessels before the additional offerings. Model a delay relative to the start of the comparison with the griddle cakes while still allowing an intermediate position. Use discrete stages. The reply assigns the mishna to the Rabbis but takes this wording as a broad interval. Test both the Rabbis’ and Abba Shaul’s detailed positions within that interval. Measure in quarter-hin units. The Sages infer the morning amount from the afternoon, while Rabbi infers the afternoon from the morning. Both require one unit at each time. -/
namespace Talmud.BroadIntervalsAndDetailedOrder
open Catalog

def paragraph4 : List String := ["ונסכים", "למוספין", "זבח", "ונסכים", "ומוספין", "לבזיכין", "והתניא", "בזיכין", "קודמין", "למוספין", "תנאי", "היא"]
def paragraph6 : List String := ["מ\"ט", "דמאן", "דאמר", "בזיכין", "קודמין", "למוספין", "גמר", "חוקה", "חוקה", "מחביתין"]
def paragraph7 : List String := ["אי", "מהתם", "גמר", "ליגמרה", "כולה", "מילתא", "מהתם", "להכי", "אהני", "ביום", "ביום", "לאחר"]
def paragraph8 : List String := ["קטורת", "של", "שחר", "היתה", "קריבה", "בין", "דם", "לאיברים", "וכו'", "מני", "אי", "רבנן", "בין", "דם", "לנרות", "מיבעי", "ליה", "אי", "אבא", "שאול", "בין", "נרות", "לאיברים", "מיבעי", "ליה"]
def paragraph9 : List String := ["לעולם", "רבנן", "היא", "ובסידרא", "לא", "קא", "מיירי"]
def paragraph12 : List String := ["תנו", "רבנן", "(במדבר", "כח,", "ז)", "ונסכו", "רביעית", "ההין", "ילמד", "של", "שחרית", "משל", "ערבית"]
def context34ap5 : List String := ["אמר", "אביי", "מסתברא", "כמאן", "דאמר", "מוספין", "קודמין", "לבזיכין", "לאו", "מי", "אמרת", "בבקר", "בבקר", "להקדים", "הכא", "נמי", "ביום", "ביום", "לאחר"]
def context34bp1 : List String := ["רבי", "אומר", "ערבית", "משל", "שחרית"]
def context34bp2 : List String := ["בשלמא", "לרבנן", "האי", "בתמיד", "של", "בין", "הערבים", "כתיב", "אלא", "ר'", "מ\"ט", "אמר", "רבה", "בר", "עולא", "אמר", "קרא", "(במדבר", "כח,", "ז)", "לכבש", "האחד", "איזהו", "כבש", "שנאמר", "בו", "אחד", "הוי", "אומר", "זה", "תמיד", "של", "שחר"]
def words : List String := paragraph4 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph12

def before (a b : Nat) := decide (a < b)
def between (x low high : Nat) := decide (low < x ∧ x < high)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context34ap5.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «abba-shaul» then decide ((words.drop 52).take 2 = ["אבא", "שאול"]) else
  if p = «rabi» then decide ((context34bp1.drop 0).take 2 = ["רבי", "אומר"]) else
  false

theorem libationsAndAdditionalOfferings (lib musaf bowls : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 6 = ["ונסכים", "למוספין", "זבח", "ונסכים", "ומוספין", "לבזיכין"]) ∧
    (lib < musaf → musaf < bowls → before lib bowls = true ∧ before bowls musaf = false) := by
  refine ⟨by decide, ?_⟩
  simp [before] <;> omega

theorem delayedButEarlier (cakes musaf : Nat) :
    ((words.drop 18).take 4 = ["גמר", "חוקה", "חוקה", "מחביתין"] ∧
     (words.drop 29).take 5 = ["להכי", "אהני", "ביום", "ביום", "לאחר"]) ∧
    ((∃ b, cakes < b ∧ b < musaf) ↔ cakes + 2 ≤ musaf) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨b, h, k⟩
    omega
  · exact fun h => ⟨cakes + 1, by omega, by omega⟩

theorem anIntervalIsNotAdjacency (b i l a : Nat) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 51).take 8 = ["אי", "אבא", "שאול", "בין", "נרות", "לאיברים", "מיבעי", "ליה"] ∧
     (words.drop 62).take 4 = ["ובסידרא", "לא", "קא", "מיירי"]) ∧
    (b < i → b < l → i < a → l < a → between i b a = true ∧ between l b a = true) := by
  refine ⟨by decide, ?_⟩
  simp [between] <;> omega

theorem oneQuarter (a m : Nat) :
    (inPassage «rabi» = true ∧
     (context34bp2.drop 20).take 2 = ["לכבש", "האחד"] ∧
     (words.drop 72).take 7 = ["רביעית", "ההין", "ילמד", "של", "שחרית", "משל", "ערבית"]) ∧
    ((a = 1 ∧ m = a) ↔ (m = 1 ∧ a = m)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BroadIntervalsAndDetailedOrder
