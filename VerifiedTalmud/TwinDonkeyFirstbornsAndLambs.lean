import VerifiedTalmud.Catalog
/-! 9a:3–4. The pair is (lambs given to the priest, whether a lamb is set aside for himself). Two males give one lamb to the priest; with a male and a female the firstborn is in doubt, so he sets aside a lamb for himself. The numbers count male and female foals. Two males give two lambs; one male and one female, or two males and a female, give one; two females and a male, or two of each, give nothing. -/
namespace Talmud.TwinDonkeyFirstbornsAndLambs
open Catalog

def paragraph3 : List String := ["מתני׳", "חמורה", "שלא", "ביכרה", "וילדה", "שני", "זכרים", "נותן", "טלה", "אחד", "לכהן", "זכר", "ונקבה", "מפריש", "טלה", "אחד", "לעצמו"]
def paragraph4 : List String := ["שתי", "חמוריו", "שלא", "ביכרו", "וילדו", "שני", "זכרים", "נותן", "שני", "טלאים", "לכהן", "זכר", "ונקבה", "או", "שני", "זכרים", "ונקבה", "נותן", "טלה", "אחד", "לכהן", "שתי", "נקבות", "וזכר", "או", "שני", "זכרים", "ושתי", "נקבות", "אין", "לכהן", "כלום"]

def words : List String := paragraph3 ++ paragraph4
abbrev oneDonkey (males females : Nat) : Nat × Bool := if females = 0 then (1, false) else (0, true)
abbrev twoDonkeys (m f : Nat) : Nat := if f = 0 then m else if f < m then 1 else if m = 1 ∧ f = 1 then 1 else 0

theorem textualCase  :
    ((words.drop 7).take 10 = ["נותן", "טלה", "אחד", "לכהן", "זכר", "ונקבה", "מפריש", "טלה", "אחד", "לעצמו"]) ∧
    (oneDonkey 2 0 = (1, false) ∧ oneDonkey 1 1 = (0, true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 11 = ["שתי", "חמוריו", "שלא", "ביכרו", "וילדו", "שני", "זכרים", "נותן", "שני", "טלאים", "לכהן"]) ∧
    (twoDonkeys 2 0 = 2 ∧ twoDonkeys 1 1 = 1 ∧ twoDonkeys 2 1 = 1 ∧ twoDonkeys 1 2 = 0 ∧ twoDonkeys 2 2 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwinDonkeyFirstbornsAndLambs
