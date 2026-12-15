import VerifiedTalmud.Catalog
/-! 64a:12–13. Count bowls by metal. Each separate row contains only one metal. At one link count full bowls passed toward the altar and empty bowls returned. Count after both transfers. -/
namespace Talmud.MetalRowsAndBowlExchange
open Catalog

def paragraph12 : List String := ["הכהנים", "עומדים", "שורות", "שורות", "ובידיהם", "בזיכי", "כסף", "ובזיכי", "זהב", "שורה", "שכולה", "כסף", "כסף", "ושורה", "שכולה", "זהב", "זהב", "לא", "היו", "מעורבין", "ולא", "היו", "לבזיכין", "שוליים", "שמא", "יניחום", "ויקרש", "הדם"]
def paragraph13 : List String := ["שחט", "ישראל", "וקבל", "הכהן", "נותנו", "לחבירו", "וחבירו", "לחבירו", "ומקבל", "את", "המלא", "ומחזיר", "את", "הריקן", "כהן", "הקרוב", "אצל", "המזבח", "זורקו", "זריקה", "אחת", "כנגד", "היסוד"]

def words : List String := paragraph12 ++ paragraph13
abbrev uniformRow (silver gold : Nat) : Prop := (silver = 0 ∨ gold = 0) ∧ 0 < silver + gold
abbrev exchangeCount (forward back : Nat) := (forward + 1, back + 1)

theorem textualCase (s g : Nat) :
    ((words.drop 9).take 11 = ["שורה", "שכולה", "כסף", "כסף", "ושורה", "שכולה", "זהב", "זהב", "לא", "היו", "מעורבין"]) ∧
    (0 < s → 0 < g → uniformRow s 0 ∧ uniformRow 0 g ∧ ¬ uniformRow s g) := by
  refine ⟨by decide, ?_⟩
  unfold uniformRow; omega

theorem consequence (f b : Nat) :
    ((words.drop 32).take 10 = ["נותנו", "לחבירו", "וחבירו", "לחבירו", "ומקבל", "את", "המלא", "ומחזיר", "את", "הריקן"]) ∧
    ((exchangeCount f b).1 = (exchangeCount f b).2 ↔ f = b) := by
  refine ⟨by decide, ?_⟩
  simp

end Talmud.MetalRowsAndBowlExchange
