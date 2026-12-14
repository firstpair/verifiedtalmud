import VerifiedTalmud.Catalog
/-! 119b:2. The flags mark running and passing. Ahimaaz ran and passed the Kushite, coming before him. Three: Ahimaaz from Rav Naḥman bar Yitzḥak, “he passed before them” from Abaye, and “their king shall pass before them” from some. The model adds one for each source. -/
namespace Talmud.AhimaazOvertookTheKushite
open Catalog

def words : List String := ["מאי", "משמע", "דהאי", "עובר", "לישנא", "דאקדומי", "הוא", "א\"ר", "נחמן", "בר", "יצחק", "דכתיב", "(שמואל", "ב", "יח,", "כג)", "וירץ", "אחימעץ", "דרך", "הככר", "ויעבור", "את", "הכושי", "אביי", "אמר", "מהכא", "(בראשית", "לג,", "ג)", "והוא", "עבר", "לפניהם", "איכא", "דאמרי", "מהכא", "(מיכה", "ב,", "יג)", "ויעבור", "מלכם", "לפניהם", "וה'", "בראשם"]

abbrev overtook (ran passed : Bool) := ran && passed
abbrev proofs (nahman abaye others : Nat) : Nat := nahman + abaye + others

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 8).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «abaye» then decide ((words.drop 23).take 2 = ["אביי", "אמר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 7 = ["וירץ", "אחימעץ", "דרך", "הככר", "ויעבור", "את", "הכושי"]) ∧
    (overtook true true = true ∧ overtook r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (n : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 38).take 3 = ["ויעבור", "מלכם", "לפניהם"]) ∧
    (proofs 1 1 1 = 3 ∧ proofs 1 1 n = 2 + n) := by
  refine ⟨by decide, ?_⟩
  unfold proofs
  omega

end Talmud.AhimaazOvertookTheKushite
