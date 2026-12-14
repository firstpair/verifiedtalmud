import VerifiedTalmud.Catalog
/-! 101b:3–4. The first flag marks a court of Israelites, the second a court of converts, which is excluded. The first flag marks that they were present, the second that they answered together “the one whose shoe was removed.” -/
namespace Talmud.CourtOfIsraelitesForHalitza
open Catalog

def paragraph3 : List String := ["ואידך", "האי", "ישראל", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדתני", "רב", "שמואל", "בר", "יהודה", "בישראל", "בב\"ד", "של", "ישראל", "ולא", "בב\"ד", "של", "גרים"]
def paragraph4 : List String := ["ואידך", "בישראל", "אחרינא", "כתיב", "ואידך", "מיבעי", "ליה", "לכדתניא", "א\"ר", "יהודה", "פעם", "אחת", "היינו", "יושבין", "לפני", "רבי", "טרפון", "ובאה", "יבמה", "לחלוץ", "ואמר", "לנו", "ענו", "כולכם", "חלוץ", "הנעל"]

def words : List String := paragraph3 ++ paragraph4
abbrev validCourt (israelites converts : Bool) := israelites && !converts
abbrev allRespond (present answered : Bool) := present && answered

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 9).take 4 = ["רב", "שמואל", "בר", "יהודה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 3 = ["יהודה", "פעם", "אחת"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 35).take 3 = ["לפני", "רבי", "טרפון"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-shmuel-b-yehudah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 15).take 3 = ["של", "ישראל", "ולא"] ∧
     (words.drop 19).take 2 = ["של", "גרים"]) ∧
    (validCourt true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-shmuel-b-yehudah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 43).take 4 = ["ענו", "כולכם", "חלוץ", "הנעל"]) ∧
    (allRespond true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CourtOfIsraelitesForHalitza
