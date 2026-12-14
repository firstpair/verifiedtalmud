import VerifiedTalmud.Catalog
/-! 17b:10–12. Count the coil of warp and the coil of woof once each. The man tested is Rabbi Elazar ben Perata, who is not named in these paragraphs. The flags record that miracles occurred for the accused in every other charge and that the witness acts from malice. Elijah argues that a miracle will occur here as well, so the testimony only shows the witness’s malice. -/
namespace Talmud.WarpWoofAndTheWitness
open Catalog

def paragraph10 : List String := ["אייתו", "ליה", "תרי", "קיבורי", "אמרו", "ליה", "הי", "דשתיא", "והי", "דערבא", "איתרחיש", "ליה", "ניסא", "אתיא", "זיבוריתא", "אותיבא", "על", "דשתיא", "ואתאי", "זיבורא", "ויתיב", "על", "דערבא", "אמר", "להו", "האי", "דשתיא", "והאי", "דערבא"]
def paragraph11 : List String := ["א\"ל", "ומ\"ט", "לא", "אתית", "לבי", "אבידן", "אמר", "להו", "זקן", "הייתי", "ומתיירא", "אני", "שמא", "תרמסוני", "ברגליכם", "[אמרו]", "ועד", "האידנא", "כמה", "סבי", "איתרמוס", "אתרחיש", "ניסא", "ההוא", "יומא", "אירמס", "חד", "סבא"]
def paragraph12 : List String := ["ומ\"ט", "קא", "שבקת", "עבדך", "לחירות", "אמר", "להו", "לא", "היו", "דברים", "מעולם", "קם", "חד", "[מינייהו]", "לאסהודי", "ביה", "אתא", "אליהו", "אידמי", "ליה", "כחד", "מחשובי", "דמלכותא", "א\"ל", "מדאתרחיש", "ליה", "ניסא", "בכולהו", "בהא", "נמי", "אתרחיש", "ליה", "ניסא", "וההוא", "גברא", "בישותיה", "הוא", "דקא", "אחוי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev pressOn (miraclesInAllElse malice : Bool) := !miraclesInAllElse && !malice

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 73).take 2 = ["אתא", "אליהו"]) else
  false

theorem textualCase (warp woof : Nat) :
    (inPassage «elijah» = true ∧
     (words.drop 0).take 4 = ["אייתו", "ליה", "תרי", "קיבורי"]) ∧
    (warp = 1 → woof = 1 → warp + woof = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 81).take 9 = ["מדאתרחיש", "ליה", "ניסא", "בכולהו", "בהא", "נמי", "אתרחיש", "ליה", "ניסא"]) ∧
    (pressOn true m = false ∧ (pressOn false m = true ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WarpWoofAndTheWitness
