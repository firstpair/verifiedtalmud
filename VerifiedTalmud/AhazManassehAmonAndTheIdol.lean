import VerifiedTalmud.Catalog
/-! 103b:8. Places: 1 the upper chamber, 2 the Sanctuary, 3 the Holy of Holies. Each king brought the idol further in, and Amon brought it into the Holy of Holies. -/
namespace Talmud.AhazManassehAmonAndTheIdol
open Catalog

def words : List String := ["אחז", "העמידו", "בעלייה", "שנאמר", "(מלכים", "ב", "כג,", "יב)", "ואת", "המזבחות", "אשר", "על", "הגג", "עליית", "אחז", "וגו'", "מנשה", "העמידו", "בהיכל", "שנאמר", "(מלכים", "ב", "כא,", "ז)", "וישם", "את", "פסל", "האשרה", "אשר", "עשה", "בבית", "אשר", "אמר", "ה'", "אל", "דוד", "ואל", "שלמה", "[בנו]", "בבית", "הזה", "ובירושלים", "אשר", "בחרתי", "מכל", "שבטי", "ישראל", "אשים", "את", "שמי", "לעולם", "אמון", "הכניסו", "לבית", "קדשי", "הקדשים", "שנאמר", "(ישעיהו", "כח,", "כ)", "כי", "קצר", "המצע", "מהשתרע", "והמסכה", "צרה", "כהתכנס"]

abbrev placement (king : Person) : Nat := if king = «ahaz» then 1 else if king = «menasseh-(king-of-judah)» then 2 else if king = «amon» then 3 else 0

def inPassage (p : Person) : Bool :=
  if p = «ahaz» then decide ((words.drop 0).take 2 = ["אחז", "העמידו"]) else
  if p = «menasseh-(king-of-judah)» then decide ((words.drop 16).take 2 = ["מנשה", "העמידו"]) else
  if p = «amon» then decide ((words.drop 51).take 2 = ["אמון", "הכניסו"]) else
  false

theorem textualCase  :
    (inPassage «ahaz» = true ∧
     inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «amon» = true ∧
     (words.drop 0).take 3 = ["אחז", "העמידו", "בעלייה"]) ∧
    (placement «ahaz» = 1 ∧ placement «menasseh-(king-of-judah)» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ahaz» = true ∧
     inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «amon» = true ∧
     (words.drop 51).take 5 = ["אמון", "הכניסו", "לבית", "קדשי", "הקדשים"]) ∧
    (placement «amon» = 3 ∧ placement «menasseh-(king-of-judah)» < placement «amon») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AhazManassehAmonAndTheIdol
