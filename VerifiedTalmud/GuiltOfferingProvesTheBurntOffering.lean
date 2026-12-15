import VerifiedTalmud.Catalog
/-! 67a:3. Rabbi Eliezer (written ר"א; the mishna’s dispute and the English settle it as Rabbi Eliezer) says it changed its name and yet misuse applies. The flags mark his view, an offering of the most sacred order and a change of name. So too the burnt offering: on his view misuse applies whether or not its name was changed. -/
namespace Talmud.GuiltOfferingProvesTheBurntOffering
open Catalog

def words : List String := ["גמ׳", "תניא", "אמר", "לו", "ר\"א", "לרבי", "יהושע", "אשם", "ששחטו", "בצפון", "לשם", "שלמים", "יוכיח", "ששינה", "את", "שמו", "ומועלין", "בו", "ואף", "אתה", "אל", "תתמה", "על", "העולה", "שאע\"פ", "ששינה", "את", "שמה", "שימעלו", "בה"]

abbrev misuse (eliezer mostSacred changedName : Bool) : Bool := mostSacred && (eliezer || !changedName)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 3 = ["אמר", "לו", "ר\"א"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 5).take 2 = ["לרבי", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 13).take 5 = ["ששינה", "את", "שמו", "ומועלין", "בו"]) ∧
    (misuse true true true = true ∧ misuse false true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 24).take 6 = ["שאע\"פ", "ששינה", "את", "שמה", "שימעלו", "בה"]) ∧
    (misuse true true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GuiltOfferingProvesTheBurntOffering
