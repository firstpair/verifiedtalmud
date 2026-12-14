import VerifiedTalmud.Catalog
/-! 85a:15. The first flag marks a priest already serving on the altar. Rabbi Akiva, who expounds the verse, appears only as an abbreviation and is not linked. The rule that he is not taken down was taught only for execution. To save a life he is taken down even from on top of the altar, as the continuation states. -/
namespace Talmud.FromBesideTheAltar
open Catalog

def words : List String := ["נענה", "ר\"ע", "ואמר", "(שמות", "כא,", "יד)", "וכי", "יזיד", "איש", "על", "רעהו", "וגו'", "מעם", "מזבחי", "תקחנו", "למות", "מעם", "מזבחי", "ולא", "מעל", "מזבחי", "ואמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "לא", "שנו", "אלא", "להמית"]

abbrev takenDown (onAltar toSaveLife : Bool) : Bool := !onAltar || toSaveLife

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 22).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 5 = ["אמר", "רבי", "יוחנן", "לא", "שנו"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 5 = ["מעם", "מזבחי", "ולא", "מעל", "מזבחי"]) ∧
    (takenDown false false = true ∧ takenDown true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 4 = ["לא", "שנו", "אלא", "להמית"]) ∧
    (takenDown a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FromBesideTheAltar
