import VerifiedTalmud.Catalog
/-! 44a:10. Rav Yehuda transmits Shmuel’s report in the name of Rabbi Elazar son of Rabbi Shimon. Give the base a positive value, and treat each date as effective at its start. The competing formulas differ only from betrothal until marriage. The stated decision places both components at marriage. The other opinion starts the supplement there too, so increasing it never changes the difference for any sale date. -/
namespace Talmud.OneLienDateOrTwo
open Catalog

def words : List String := ["וחכ\"א", "אחד", "זה", "ואחד", "זה", "מן", "הנישואין", "והלכתא", "אחד", "זה", "ואחד", "זה", "מן", "הנישואין:"]
def context44ap9 : List String := ["מאי", "הוי", "עלה", "דכתובה", "ת\"ש", "דאמר", "רב", "יהודה", "אמר", "שמואל", "משום", "ר\"א", "בר\"ש", "מנה", "מאתים", "מן", "האירוסין", "ותוספת", "מן", "הנישואין"]


def secured (start sale amount : Nat) := if start ≤ sale then amount else 0
def splitLien (e w s base extra : Nat) := secured e s base + secured w s extra
def singleLien (w s base extra : Nat) := secured w s (base + extra)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context44ap9.drop 5).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((context44ap9.drop 8).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((context44ap9.drop 10).take 3 = ["משום", "ר\"א", "בר\"ש"]) else
  false

theorem interval (e w s b x : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (context44ap9.drop 13).take 7 = ["מנה", "מאתים", "מן", "האירוסין", "ותוספת", "מן", "הנישואין"] ∧
     (words.drop 0).take 7 = ["וחכ\"א", "אחד", "זה", "ואחד", "זה", "מן", "הנישואין"]) ∧
    (e ≤ w → 0 < b → (splitLien e w s b x ≠ singleLien w s b x ↔ e ≤ s ∧ s < w)) := by
  refine ⟨by decide, ?_⟩
  by_cases h : e ≤ s <;> by_cases k : w ≤ s <;> simp [splitLien, singleLien, secured, h, k] <;> omega

theorem supplement (e w s b x : Nat) :
    ((context44ap9.drop 13).take 7 = ["מנה", "מאתים", "מן", "האירוסין", "ותוספת", "מן", "הנישואין"] ∧
     (words.drop 7).take 7 = ["והלכתא", "אחד", "זה", "ואחד", "זה", "מן", "הנישואין:"]) ∧
    (splitLien e w s b x - singleLien w s b x = splitLien e w s b 0 - singleLien w s b 0) := by
  refine ⟨by decide, ?_⟩
  by_cases h : e ≤ s <;> by_cases k : w ≤ s <;> simp [splitLien, singleLien, secured, h, k] <;> omega

end Talmud.OneLienDateOrTwo
