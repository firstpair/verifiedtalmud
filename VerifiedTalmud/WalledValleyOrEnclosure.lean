import VerifiedTalmud.Catalog
/-! 7a:1–2. A kor is thirty se’a, so one kor and two kor both exceed two se’a. Code the name valley as one and enclosure as two. With partitions the place is called an enclosure, so Ulla does not apply his own report from Rabbi Yoḥanan; Rav Ashi explains the mishna otherwise. -/
namespace Talmud.WalledValleyOrEnclosure
open Catalog

def paragraph1 : List String := ["כגון", "דאית", "לה", "מחיצות", "וכי", "הא", "דאמר", "עולא", "א\"ר", "יוחנן", "קרפף", "יותר", "מבית", "סאתים", "שלא", "הוקף", "לדירה", "ואפילו", "כור", "ואפילו", "כוריים", "הזורק", "לתוכו", "חייב", "מ\"ט", "מחיצה", "היא", "אלא", "שמחוסרת", "דיורין"]
def paragraph2 : List String := ["בשלמא", "רב", "אשי", "לא", "אמר", "כדעולא", "אלא", "עולא", "מ\"ט", "לא", "אמר", "כשמעתיה", "אמר", "לך", "אי", "דאית", "לה", "מחיצות", "בקעה", "קרי", "לה", "קרפף", "היא", "ורב", "אשי", "רה\"י", "קתני:"]

def words : List String := paragraph1 ++ paragraph2
abbrev name (partitions : Bool) : Nat := if partitions then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 6).take 2 = ["דאמר", "עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["יוחנן", "קרפף"]) else
  if p = «rav-ashi» then decide ((words.drop 31).take 4 = ["רב", "אשי", "לא", "אמר"]) else
  false

theorem textualCase (s k d : Nat) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 11 = ["קרפף", "יותר", "מבית", "סאתים", "שלא", "הוקף", "לדירה", "ואפילו", "כור", "ואפילו", "כוריים"]) ∧
    (s = 2 → k = 30 → d = 2 * k → s < k ∧ k < d ∧ d = 60) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 44).take 9 = ["אי", "דאית", "לה", "מחיצות", "בקעה", "קרי", "לה", "קרפף", "היא"]) ∧
    (name true = 2 ∧ name false = 1 ∧ name true ≠ name false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WalledValleyOrEnclosure
