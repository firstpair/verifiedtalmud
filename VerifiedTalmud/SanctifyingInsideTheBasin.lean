import VerifiedTalmud.Catalog
/-! 21a:3–4. The flag is the lenient side of the dilemma. “From it” suggests drawing out, not dipping inside. Dipping counts only on the lenient side; drawing from the basin always counts. Water: 0 cave water, 1 basin water. Service after immersion in cave water is invalid; Rav Naḥman bar Yitzḥak infers that it is valid in basin water. -/
namespace Talmud.SanctifyingInsideTheBasin
open Catalog

def paragraph3 : List String := ["איבעיא", "להו", "מהו", "לקדש", "ידיו", "[ורגליו]", "בכיור", "(שמות", "ל,", "יט)", "ממנו", "אמר", "רחמנא", "ולא", "בתוכו", "או", "דלמא", "אפילו", "בתוכו"]
def paragraph4 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "תא", "שמע", "או", "שטבל", "במי", "מערה", "ועבד", "עבודתו", "פסולה", "הא", "מי", "כיור", "דומיא", "דמי", "מערה", "ועבד", "עבודתו", "כשרה"]

def words : List String := paragraph3 ++ paragraph4
abbrev sanctified (fromBasin inBasin lenient : Bool) : Bool := fromBasin || (inBasin && lenient)
abbrev serviceValid (water : Nat) : Bool := water != 0
abbrev cites (p : Person) : Bool := decide (p = «rav-nahman-b-yitzhak»)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 20).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 10).take 5 = ["ממנו", "אמר", "רחמנא", "ולא", "בתוכו"]) ∧
    (sanctified false true false = false ∧ sanctified false true true = true ∧ sanctified true false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 26).take 7 = ["או", "שטבל", "במי", "מערה", "ועבד", "עבודתו", "פסולה"]) ∧
    (serviceValid 0 = false ∧ serviceValid 1 = true ∧ cites «rav-nahman-b-yitzhak» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SanctifyingInsideTheBasin
