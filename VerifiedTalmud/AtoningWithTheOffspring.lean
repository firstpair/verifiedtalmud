import VerifiedTalmud.Catalog
/-! 25b:13–14. Rava suggests another ground: a person may gain atonement from the increase of consecrated property. Rav Hamnuna replies that Rabbi Elazar, the pupil, sat before Rabbi Yoḥanan, who did not give Rava’s answer. -/
namespace Talmud.AtoningWithTheOffspring
open Catalog

def paragraph13 : List String := ["מתקיף", "לה", "רבא", "ממאי", "דטעמא", "דרבי", "יוחנן", "אם", "שיירו", "משוייר", "דלמא", "היינו", "טעמא", "דר'", "יוחנן", "דאדם", "מתכפר", "בשבח", "הקדש"]
def paragraph14 : List String := ["אמר", "ליה", "רב", "המנונא", "רבי", "אלעזר", "תלמידיה", "דרבי", "יוחנן", "ויתיב", "לקמיה", "דרבי", "יוחנן", "ולא", "אהדר", "ליה", "האי", "שינויא", "ואת", "אמרת", "טעמא", "דר'", "יוחנן", "משום", "דאדם", "מתכפר", "בשבח", "הקדש"]

def words : List String := paragraph13 ++ paragraph14
abbrev explained (reservationStands atonesByGain : Bool) := reservationStands || atonesByGain
def seated (master : Bool) : Person := if master then «rabbi-yochanan-b-napacha» else «rabbi-elazar-b-pedat»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["לה", "רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["דרבי", "יוחנן", "אם"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 23).take 3 = ["רבי", "אלעזר", "תלמידיה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 15).take 4 = ["דאדם", "מתכפר", "בשבח", "הקדש"]) ∧
    (explained false g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 28).take 9 = ["ויתיב", "לקמיה", "דרבי", "יוחנן", "ולא", "אהדר", "ליה", "האי", "שינויא"]) ∧
    (seated true = «rabbi-yochanan-b-napacha» ∧ seated false = «rabbi-elazar-b-pedat») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AtoningWithTheOffspring
