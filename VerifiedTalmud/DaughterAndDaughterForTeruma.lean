import VerifiedTalmud.Catalog
/-! 69a:2–3. As Rabbi Abba said in Rav’s name: “daughter” and “and a daughter.” The flags are Rabbi Akiva’s use of the extra vav and the Rabbis’ use of a whole extra word. No: even the Rabbis can derive it, since the whole word “and a daughter” is superfluous. -/
namespace Talmud.DaughterAndDaughterForTeruma
open Catalog

def paragraph2 : List String := ["אשכחן", "כהנת", "לויה", "וישראלית", "מנא", "לן", "כדאמר", "ר'", "אבא", "אמר", "רב", "בת", "ובת", "ה\"נ", "בת", "ובת"]
def paragraph3 : List String := ["כמאן", "כרבי", "עקיבא", "דדריש", "ווי", "אפילו", "תימא", "רבנן", "כולה", "ובת", "קרא", "יתירא", "הוא"]

def words : List String := paragraph2 ++ paragraph3
abbrev derivable (akivaVav wholeWordExtra : Bool) : Bool := akivaVav || wholeWordExtra

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 6).take 4 = ["כדאמר", "ר'", "אבא", "אמר"]) else
  if p = «rav» then decide ((words.drop 9).take 3 = ["אמר", "רב", "בת"]) else
  if p = «rabbi-akiva» then decide ((words.drop 17).take 2 = ["כרבי", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 7 = ["כדאמר", "ר'", "אבא", "אמר", "רב", "בת", "ובת"]) ∧
    (derivable true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 8 = ["אפילו", "תימא", "רבנן", "כולה", "ובת", "קרא", "יתירא", "הוא"]) ∧
    (derivable false true = true ∧ derivable false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DaughterAndDaughterForTeruma
