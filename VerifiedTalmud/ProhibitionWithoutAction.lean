import VerifiedTalmud.Catalog
/-! 63b:1–3. The first flag is false for the view that requires an action. Rabbi Yaakov is not linked because the name is shared. From Rabbi Yaakov’s wording the Gemara infers that Rabbi Yehuda gives lashes even where there is no action; the case at hand is exempted by its verse. -/
namespace Talmud.ProhibitionWithoutAction
open Catalog

def paragraph1 : List String := ["לומר", "שאין", "לוקין", "עליו", "דברי", "רבי", "יהודה"]
def paragraph2 : List String := ["רבי", "יעקב", "אומר", "לא", "מן", "השם", "הוא", "זה", "אלא", "משום", "דהוה", "ליה", "לאו", "שאין", "בו", "מעשה", "וכל", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו"]
def paragraph3 : List String := ["מכלל", "דרבי", "יהודה", "סבר", "לוקין", "עליו:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev lashes (yehudaGeneralView hasAction : Bool) := yehudaGeneralView || hasAction

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 8 = ["וכל", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו"]) ∧
    (lashes false a = false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 6 = ["מכלל", "דרבי", "יהודה", "סבר", "לוקין", "עליו:"]) ∧
    (lashes true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ProhibitionWithoutAction
