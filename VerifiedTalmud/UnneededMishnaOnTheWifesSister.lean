import VerifiedTalmud.Catalog
/-! 50a:4. If his wife died he may marry her sister, and likewise if his yevama died. Either death permits the sister. Rabbi Yehuda HaNasi taught an unneeded mishna here: the Torah states the rule outright, and the mishna adds nothing. The first flag says the Torah is explicit, the second that the mishna adds nothing new. -/
namespace Talmud.UnneededMishnaOnTheWifesSister
open Catalog

def words : List String := ["אשתו", "שמתה", "וכו'", "יבמתו", "שמתה", "וכו':", "אמר", "רב", "יוסף", "כאן", "שנה", "רבי", "משנה", "שאינה", "צריכה:"]

abbrev unneeded (torahExplicit noNovelty : Bool) : Bool := torahExplicit && noNovelty
abbrev permittedSister (wifeDied : Bool) (yevamaDied : Bool) : Bool := wifeDied || yevamaDied

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rabi» then decide ((words.drop 10).take 2 = ["שנה", "רבי"]) else
  false

theorem textualCase (w y : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["אשתו", "שמתה", "וכו'", "יבמתו", "שמתה"]) ∧
    (permittedSister true y = true ∧ permittedSister w true = true ∧ permittedSister false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases y <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 9).take 6 = ["כאן", "שנה", "רבי", "משנה", "שאינה", "צריכה:"]) ∧
    (unneeded true true = true ∧ unneeded t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.UnneededMishnaOnTheWifesSister
