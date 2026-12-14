import VerifiedTalmud.Catalog
/-! 16a:1–3. The flags mark the myriad of angels and the sign that distinguishes God among them. Rabba bar bar Ḥana, citing Rabbi Yoḥanan, reads “from the myriads of holy ones” so; Rabbi Abbahu reads “preeminent above a myriad”. The flags mark the host and its Master. From “the Lord of hosts is His name”: He is the Master within His host. -/
namespace Talmud.MasterInHisHost
open Catalog

def paragraph1 : List String := ["מאי", "דרש", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "(דברים", "לג,", "ב)", "(ואתא)", "מרבבות", "קדש", "אות", "הוא", "ברבבה", "שלו"]
def paragraph2 : List String := ["ורבי", "אבהו", "אמר", "(שיר", "השירים", "ה,", "י)", "דגול", "מרבבה", "דוגמא", "הוא", "ברבבה", "שלו"]
def paragraph3 : List String := ["וריש", "לקיש", "אמר", "(ישעיהו", "מח,", "ב)", "ה'", "צבאות", "שמו", "אדון", "הוא", "בצבא", "שלו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev distinct (amongMyriad sign : Bool) := amongMyriad && sign
abbrev master (inHost lord : Bool) := inHost && lord

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 3).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «rabbi-abahu» then decide ((words.drop 20).take 2 = ["ורבי", "אבהו"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 33).take 2 = ["וריש", "לקיש"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 16).take 4 = ["אות", "הוא", "ברבבה", "שלו"]) ∧
    (distinct true true = true ∧ distinct m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 42).take 4 = ["אדון", "הוא", "בצבא", "שלו"]) ∧
    (master true true = true ∧ master h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.MasterInHisHost
