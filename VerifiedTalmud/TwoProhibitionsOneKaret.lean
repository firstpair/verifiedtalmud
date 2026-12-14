import VerifiedTalmud.Catalog
/-! 14b:3–5. Wherever there are two prohibitions and one karet, they are divided for offerings: an unwitting transgressor brings one sin offering for each prohibition. Inputs: prohibitions, karet penalties. Rabbi Hoshaya (written הושעיא) is the catalog’s Rabbi Oshaya. A woman is impure only once her blood leaves through her genitals. The flags are that blood flowed and that it left that way. -/
namespace Talmud.TwoProhibitionsOneKaret
open Catalog

def paragraph3 : List String := ["ואידך", "סבר", "כר'", "אלעזר", "א\"ר", "הושעיא", "דאמר", "רבי", "אלעזר", "אמר", "רבי", "הושעיא", "כל", "מקום", "שאתה", "מוצא", "שני", "לאוין", "וכרת", "אחד", "חלוקין", "הן", "לקרבן"]
def paragraph4 : List String := ["ואי", "בעית", "אימא", "לא", "סבר", "לה", "כר'", "אלעזר", "ונפקא", "ליה", "(ויקרא", "כ,", "יח)", "מואיש", "אשר", "ישכב", "את", "אשה", "דוה"]
def paragraph5 : List String := ["ואידך", "ההוא", "מיבעי", "ליה", "לכדרבי", "יוחנן", "דאמר", "ר'", "יוחנן", "משום", "ר'", "שמעון", "בן", "יוחי", "מנין", "שאין", "האשה", "טמאה", "עד", "שיצא", "מדוה", "דרך", "ערותה", "שנאמר", "ואיש", "אשר", "ישכב", "את", "אשה", "דוה", "וגלה", "את", "ערותה", "וגו'", "מלמד", "שאין", "האשה", "טמאה", "עד", "שיצא", "מדוה", "דרך", "ערותה:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev sinOfferings (prohibitions karet : Nat) : Nat := if karet ≥ 1 then prohibitions else 0
abbrev menstrualImpurity (bloodFlowed viaGenitals : Bool) : Bool := bloodFlowed && viaGenitals

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 4 = ["דאמר", "רבי", "אלעזר", "אמר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 9).take 4 = ["אמר", "רבי", "הושעיא", "כל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 48).take 4 = ["דאמר", "ר'", "יוחנן", "משום"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 52).take 4 = ["ר'", "שמעון", "בן", "יוחי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 11 = ["כל", "מקום", "שאתה", "מוצא", "שני", "לאוין", "וכרת", "אחד", "חלוקין", "הן", "לקרבן"]) ∧
    (sinOfferings 2 1 = 2 ∧ sinOfferings 2 0 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 56).take 9 = ["מנין", "שאין", "האשה", "טמאה", "עד", "שיצא", "מדוה", "דרך", "ערותה"]) ∧
    (menstrualImpurity true false = false ∧ menstrualImpurity true true = true ∧ menstrualImpurity false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TwoProhibitionsOneKaret
