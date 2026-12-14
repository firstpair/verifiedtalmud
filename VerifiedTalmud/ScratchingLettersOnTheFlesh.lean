import VerifiedTalmud.Catalog
/-! 104b:5. The flag marks Rabbi Eliezer’s view: he holds him liable to a sin offering, and the Sages exempt him. The flag marks a sane source. The case he cites was of a madman, and no proof is brought from madmen. -/
namespace Talmud.ScratchingLettersOnTheFlesh
open Catalog

def words : List String := ["המסרט", "על", "בשרו:", "תניא", "אמר", "להן", "רבי", "אליעזר", "לחכמים", "והלא", "בן", "סטדא", "הוציא", "כשפים", "ממצרים", "בסריטה", "שעל", "בשרו", "אמרו", "לו", "שוטה", "היה", "ואין", "מביאין", "ראיה", "מן", "השוטים:", "[הוספה", "מחסרונות", "הש\"ס:", "בן", "סטדא", "בן", "פנדירא", "הוא", "אמר", "רב", "חסדא", "בעל", "סטדא", "בועל", "פנדירא", "בעל", "פפוס", "בן", "יהודה", "הוא", "אמו", "סטדא", "אמו", "מרים", "מגדלא", "שיער", "נשיא", "הואי", "כדאמרינן", "בפומדיתא", "סטת", "דא", "מבעלה:]"]

abbrev liable (eliezer : Bool) : Bool := eliezer
abbrev admissibleProof (sourceSane : Bool) : Bool := sourceSane

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 5 = ["אמר", "להן", "רבי", "אליעזר", "לחכמים"]) ∧
    (liable true = true ∧ liable false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 18).take 8 = ["אמרו", "לו", "שוטה", "היה", "ואין", "מביאין", "ראיה", "מן"]) ∧
    (admissibleProof false = false ∧ admissibleProof true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScratchingLettersOnTheFlesh
