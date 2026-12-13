import VerifiedTalmud.Catalog
/-! 29b:2. Immersion counts in this hypothetical sequence only. Compare the schools with Rabbi Yosei son of Rabbi Yehuda’s single final immersion. -/
namespace Talmud.CountsAtTheEnd
open Catalog

def words : List String := ["משמשת", "לאור", "שלשים", "וחמש", "ומטבילין", "אותה", "תשעים", "וחמש", "טבילות", "דברי", "ב\"ש", "וב\"ה", "אומרים", "שלשים", "וחמש", "רבי", "יוסי", "בר'", "יהודה", "אומר", "דיה", "לטבילה", "שתהא", "באחרונה"]

def extra (n : Nat) := n - 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 15).take 4 = ["רבי", "יוסי", "בר'", "יהודה"]) else
  false

theorem counts  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 6).take 3 = ["תשעים", "וחמש", "טבילות"] ∧
     (words.drop 11).take 4 = ["וב\"ה", "אומרים", "שלשים", "וחמש"] ∧
     (words.drop 20).take 4 = ["דיה", "לטבילה", "שתהא", "באחרונה"]) ∧
    (extra 95 = 94 ∧ extra 35 = 34 ∧ extra 1 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem difference (n : Nat) (h : n ≤ 35) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 6).take 3 = ["תשעים", "וחמש", "טבילות"] ∧
     (words.drop 2).take 2 = ["שלשים", "וחמש"] ∧
     (words.drop 21).take 3 = ["לטבילה", "שתהא", "באחרונה"]) ∧
    ((95 - n) - (35 - n) = 60) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CountsAtTheEnd
