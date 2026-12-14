import VerifiedTalmud.Catalog
/-! 74a:12–14. One for itself, one for the verbal analogy and one for the further teaching. The Rabbi Yitzḥak whom Rava cites is not linked. Three in the Paschal passage and three in the tithe passage, the latter assigned to its own matter, to Rabbi Abbahu’s report of Rabbi Yoḥanan and to Reish Lakish. -/
namespace Talmud.ThreeTimesOfIt
open Catalog

def paragraph12 : List String := ["מאי", "מופני", "אמר", "רבא", "א\"ר", "יצחק", "תלתא", "(שמות", "יב,", "ט)", "ממנו", "כתיבי", "בפסח", "חד", "לגופיה", "וחד", "לגזירה", "שוה", "וחד"]
def paragraph13 : List String := ["למאן", "דאמר", "בא", "הכתוב", "ליתן", "לך", "עשה", "אחר", "לא", "תעשה", "איידי", "דכתיב", "נותר", "כתיב", "נמי", "ממנו", "ולמאן", "דאמר", "ליתן", "לו", "בקר", "שני", "לשריפתו", "איידי", "דכתיב", "עד", "בקר", "כתיב", "נמי", "ממנו"]
def paragraph14 : List String := ["תלתא", "ממנו", "כתיבי", "במעשר", "חד", "לגופיה", "וחד", "לדרבי", "אבהו", "א\"ר", "יוחנן", "וחד", "לדריש", "לקיש"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 56).take 2 = ["לדרבי", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 59).take 2 = ["יוחנן", "וחד"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 61).take 2 = ["לדריש", "לקיש"]) else
  false

theorem textualCase (itself analogy further : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 10).take 9 = ["ממנו", "כתיבי", "בפסח", "חד", "לגופיה", "וחד", "לגזירה", "שוה", "וחד"]) ∧
    (itself = 1 → analogy = 1 → further = 1 → itself + analogy + further = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (pesach tithe : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 49).take 4 = ["תלתא", "ממנו", "כתיבי", "במעשר"]) ∧
    (pesach = 3 → tithe = 3 → pesach + tithe = 6 ∧ pesach = tithe) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeTimesOfIt
